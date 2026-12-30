// External route support for Skydive. No VPN configuration is created or started.
import DeviceHubTransport
import PhoneProbeCore
import Darwin
import Foundation

/// Check the actual endpoint immediately before use. Never trust an advertised
/// name, a private subnet, or the mere presence of a VPN as proof of locality.
enum LocalPhoneAddress {
    static func contains(address: Data, scopeID: UInt32) -> Bool {
        guard address.count == 4 || address.count == 16,
              address.contains(where: { $0 != 0 }) else { return false }
        let bytes = Array(address)
        let linkLocal = bytes.count == 16 && bytes[0] == 0xfe && (bytes[1] & 0xc0) == 0x80
        guard !linkLocal || scopeID != 0 else { return false }

        var head: UnsafeMutablePointer<ifaddrs>?
        guard getifaddrs(&head) == 0, let first = head else { return false }
        defer { freeifaddrs(first) }
        var cursor = head
        while let entry = cursor {
            let item = entry.pointee
            cursor = item.ifa_next
            guard item.ifa_flags & UInt32(IFF_UP) != 0,
                  let name = item.ifa_name, let socket = item.ifa_addr else { continue }
            let interface = String(cString: name)
            guard interface == "en0" || interface == "lo0" else { continue }
            let index = if_nametoindex(name)
            guard index != 0, scopeID == 0 || scopeID == index else { continue }

            let raw = UnsafeRawPointer(socket)
            let length = Int(socket.pointee.sa_len)
            switch Int32(socket.pointee.sa_family) {
            case AF_INET where bytes.count == 4 && length >= MemoryLayout<sockaddr_in>.size:
                let ip = raw.load(as: sockaddr_in.self).sin_addr
                if withUnsafeBytes(of: ip, { $0.elementsEqual(bytes) }) { return true }
            case AF_INET6 where bytes.count == 16 && length >= MemoryLayout<sockaddr_in6>.size:
                let local = raw.load(as: sockaddr_in6.self)
                guard local.sin6_scope_id == 0 || local.sin6_scope_id == index else { continue }
                var ip = withUnsafeBytes(of: local.sin6_addr) { Array($0) }
                if linkLocal {
                    // Darwin can embed the interface index in the local address.
                    let zone = UInt32(ip[2]) << 8 | UInt32(ip[3])
                    guard zone == 0 || zone == index else { continue }
                    ip[2] = 0
                    ip[3] = 0
                }
                if ip == bytes { return true }
            default: continue
            }
        }
        return false
    }
}

/// Confirm an external TCP reflector by connecting back to our own short-lived
/// listener on the VPN interface. No payload, pairing data or device IDs are sent.
enum PhoneLoopbackCheck {
    private static func socketAddress<T>(_ value: inout sockaddr_in,
        _ body: (UnsafeMutablePointer<sockaddr>, socklen_t) -> T) -> T {
        withUnsafeMutablePointer(to: &value) { pointer in
            pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                body($0, socklen_t(MemoryLayout<sockaddr_in>.size))
            }
        }
    }

    private static func local(_ fd: Int32) -> sockaddr_in? {
        var result = sockaddr_in()
        let rc = socketAddress(&result) { address, length in
            var size = length
            return getsockname(fd, address, &size)
        }
        return rc == 0 && result.sin_family == sa_family_t(AF_INET) ? result : nil
    }

    static func reflected() async -> Bool {
        guard !Task.isCancelled,
              let route = try? ConnectionRoute(mode: .localVPN, peer: "10.7.0.1"),
              VPNRouteCheck.status(for: route) == .tunnel else { return false }
        var target = sockaddr_in()
        target.sin_len = UInt8(MemoryLayout<sockaddr_in>.size)
        target.sin_family = sa_family_t(AF_INET)
        target.sin_port = UInt16(49152).bigEndian
        target.sin_addr.s_addr = inet_addr(route.peerHost)
        let probe = socket(AF_INET, SOCK_DGRAM, 0)
        guard probe >= 0 else { return false }
        defer { close(probe) }
        guard socketAddress(&target, { Darwin.connect(probe, $0, $1) }) == 0,
              var source = local(probe) else { return false }
        source.sin_port = 0
        let listener = socket(AF_INET, SOCK_STREAM, 0)
        guard listener >= 0 else { return false }
        defer { close(listener) }
        guard fcntl(listener, F_SETFL, O_NONBLOCK) == 0,
              socketAddress(&source, { Darwin.bind(listener, $0, $1) }) == 0,
              listen(listener, 1) == 0, let listening = local(listener) else { return false }
        target.sin_port = listening.sin_port
        let client = socket(AF_INET, SOCK_STREAM, 0)
        guard client >= 0 else { return false }
        defer { close(client) }
        guard fcntl(client, F_SETFL, O_NONBLOCK) == 0,
              socketAddress(&source, { Darwin.bind(client, $0, $1) }) == 0,
              let outgoing = local(client), outgoing.sin_port != 0,
              VPNRouteCheck.status(for: route) == .tunnel else { return false }
        let rc = socketAddress(&target) { Darwin.connect(client, $0, $1) }
        guard rc == 0 || errno == EINPROGRESS else { return false }

        for _ in 0..<40 {
            if Task.isCancelled { return false }
            var peer = sockaddr_in()
            let fd = socketAddress(&peer) { address, length in
                var size = length
                return accept(listener, address, &size)
            }
            if fd >= 0 {
                defer { close(fd) }
                return peer.sin_family == sa_family_t(AF_INET) &&
                    peer.sin_addr.s_addr == target.sin_addr.s_addr &&
                    peer.sin_port == outgoing.sin_port &&
                    VPNRouteCheck.status(for: route) == .tunnel
            }
            guard errno == EWOULDBLOCK || errno == EAGAIN else { return false }
            do { try await Task.sleep(for: .milliseconds(25)) } catch { return false }
        }
        return false
    }
}


/// Keep DeviceHub's authentication and pairing intact. Validate every native
/// session and verification, including those started again after backgrounding.
enum PhoneRouteGuard {
    static func protect(_ client: NativeSessionClient, mode: ConnectionRoute.Mode) -> NativeSessionClient {
        NativeSessionClient(capabilities: client.capabilities,
            makePairingSession: { (request) async throws(NativeSessionFailure) in
                try await client.makePairingSession(request)
            },
            makeRemoteSession: { (request) async throws(NativeSessionFailure) in
                try await check(request, mode: mode)
                return try await client.makeRemoteSession(request)
            },
            verifyRemotePairing: { (request) async throws(NativeSessionFailure) in
                try await check(request, mode: mode)
                try await client.verifyRemotePairing(request)
            })
    }

    private static func check(_ request: NativeRemoteSessionRequest, mode: ConnectionRoute.Mode)
        async throws(NativeSessionFailure) {
        let valid: Bool
        switch mode {
        case .direct:
            let endpoint = request.service.endpoint
            let lengthMatches = (endpoint.family == .ipv4 && endpoint.address.count == 4)
                || (endpoint.family == .ipv6 && endpoint.address.count == 16)
            valid = lengthMatches && LocalPhoneAddress.contains(address: endpoint.address, scopeID: endpoint.scopeID)
        case .localVPN, .vpnAdvertisedPort:
            valid = await PhoneLoopbackCheck.reflected()
        }
        guard valid && !Task.isCancelled else {
            throw NativeSessionFailure(code: "invalid_tunnel_address", stage: "native_boundary", retryable: true)
        }
    }
}
