// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Morpheus Per-Paper Zenodo Preprint Preflight, Sealed Bundle Compiler,
// & Fail-Loud Transport State Machine (Pure Swift 6.4 — SE-0458 Strict Memory Safety)
//
// Zero external dependencies; compiles cleanly under:
//   swiftc -O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety
//
// Cross-locked bit-for-bit against Pure Rust Ed. 2024 (`tests/zenodo_publisher_rust/`)
// and Python 3.12 (`tests/zenodo_paper_publisher.py`) across all 19 canonical papers
// and all 18 adversarial edge-case traps (E01-E18), including mid-run TOCTOU file/registry
// mutation guards, non-idempotent POST single-shot prohibition, metadata-first upload
// ordering, wire MD5 verification, and bundle policy enforcement (`triad` vs `pdf-only`).

import Foundation

// MARK: - Cryptographic & Integrity Primitives (Pure Safe Swift [UInt8])

let FNV_OFFSET: UInt64 = 0xCBF2_9CE4_8422_2325
let FNV_PRIME: UInt64 = 0x0100_0000_01B3

@inline(__always)
func fnv1a64Bytes(_ data: [UInt8]) -> UInt64 {
    var h = FNV_OFFSET
    for b in data {
        h ^= UInt64(b)
        h = h &* FNV_PRIME
    }
    return h
}

@inline(__always)
func fnv1a64String(_ s: String) -> UInt64 {
    var h = FNV_OFFSET
    for b in s.utf8 {
        h ^= UInt64(b)
        h = h &* FNV_PRIME
    }
    return h
}

func hex16(_ v: UInt64) -> String {
    let s = String(v, radix: 16)
    return "0x" + String(repeating: "0", count: max(0, 16 - s.count)) + s
}

func hexLower(_ bytes: [UInt8]) -> String {
    let lut: [UInt8] = Array("0123456789abcdef".utf8)
    var out = [UInt8]()
    out.reserveCapacity(bytes.count * 2)
    for b in bytes {
        out.append(lut[Int(b >> 4)])
        out.append(lut[Int(b & 0x0F)])
    }
    return String(decoding: out, as: UTF8.self)
}

@inline(__always)
func rotr32(_ x: UInt32, _ n: UInt32) -> UInt32 {
    (x >> n) | (x << (32 &- n))
}

@inline(__always)
func rotl32(_ x: UInt32, _ n: UInt32) -> UInt32 {
    (x << n) | (x >> (32 &- n))
}

let SHA256_K: [UInt32] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]

func sha256Hex(_ data: [UInt8]) -> String {
    var h0: UInt32 = 0x6a09e667
    var h1: UInt32 = 0xbb67ae85
    var h2: UInt32 = 0x3c6ef372
    var h3: UInt32 = 0xa54ff53a
    var h4: UInt32 = 0x510e527f
    var h5: UInt32 = 0x9b05688c
    var h6: UInt32 = 0x1f83d9ab
    var h7: UInt32 = 0x5be0cd19

    let origLen = data.count
    let bitLen = UInt64(origLen) &* 8
    var padded = [UInt8]()
    let padBlocks = (origLen + 9 + 63) / 64
    padded.reserveCapacity(padBlocks * 64)
    padded.append(contentsOf: data)
    padded.append(0x80)
    while (padded.count % 64) != 56 {
        padded.append(0x00)
    }
    for shift in stride(from: 56, through: 0, by: -8) {
        padded.append(UInt8((bitLen >> UInt64(shift)) & 0xFF))
    }

    var w = [UInt32](repeating: 0, count: 64)
    var off = 0
    while off < padded.count {
        for i in 0..<16 {
            let p = off + 4 * i
            w[i] = (UInt32(padded[p]) << 24)
                | (UInt32(padded[p + 1]) << 16)
                | (UInt32(padded[p + 2]) << 8)
                | UInt32(padded[p + 3])
        }
        for i in 16..<64 {
            let w15 = w[i - 15]
            let w2 = w[i - 2]
            let s0 = rotr32(w15, 7) ^ rotr32(w15, 18) ^ (w15 >> 3)
            let s1 = rotr32(w2, 17) ^ rotr32(w2, 19) ^ (w2 >> 10)
            w[i] = w[i - 16] &+ s0 &+ w[i - 7] &+ s1
        }
        var a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, hh = h7
        for i in 0..<64 {
            let s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25)
            let ch = (e & f) ^ ((~e) & g)
            let temp1 = hh &+ s1 &+ ch &+ SHA256_K[i] &+ w[i]
            let s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22)
            let maj = (a & b) ^ (a & c) ^ (b & c)
            let temp2 = s0 &+ maj
            hh = g; g = f; f = e; e = d &+ temp1
            d = c; c = b; b = a; a = temp1 &+ temp2
        }
        h0 = h0 &+ a; h1 = h1 &+ b; h2 = h2 &+ c; h3 = h3 &+ d
        h4 = h4 &+ e; h5 = h5 &+ f; h6 = h6 &+ g; h7 = h7 &+ hh
        off += 64
    }

    let words = [h0, h1, h2, h3, h4, h5, h6, h7]
    var out = [UInt8]()
    out.reserveCapacity(32)
    for word in words {
        out.append(UInt8((word >> 24) & 0xFF))
        out.append(UInt8((word >> 16) & 0xFF))
        out.append(UInt8((word >> 8) & 0xFF))
        out.append(UInt8(word & 0xFF))
    }
    return hexLower(out)
}

let MD5_S: [UInt32] = [
    7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22,
    5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20,
    4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23,
    6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
]
let MD5_K: [UInt32] = [
    0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
    0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
    0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
    0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
    0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
    0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
    0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
    0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391,
]

/// RFC 1321 wire-checksum digest strictly for Zenodo Bucket API `checksum: "md5:<hex>"` parity.
func wireMd5Hex(_ data: [UInt8]) -> String {
    var a0: UInt32 = 0x67452301
    var b0: UInt32 = 0xefcdab89
    var c0: UInt32 = 0x98badcfe
    var d0: UInt32 = 0x10325476

    let origLen = data.count
    let bitLen = UInt64(origLen) &* 8
    var padded = [UInt8]()
    padded.reserveCapacity(((origLen + 9 + 63) / 64) * 64)
    padded.append(contentsOf: data)
    padded.append(0x80)
    while (padded.count % 64) != 56 {
        padded.append(0x00)
    }
    for shift in stride(from: 0, through: 56, by: 8) {
        padded.append(UInt8((bitLen >> UInt64(shift)) & 0xFF))
    }

    var m = [UInt32](repeating: 0, count: 16)
    var off = 0
    while off < padded.count {
        for i in 0..<16 {
            let p = off + 4 * i
            m[i] = UInt32(padded[p])
                | (UInt32(padded[p + 1]) << 8)
                | (UInt32(padded[p + 2]) << 16)
                | (UInt32(padded[p + 3]) << 24)
        }
        var a = a0, b = b0, c = c0, d = d0
        for i in 0..<64 {
            let f: UInt32
            let g: Int
            if i < 16 {
                f = (b & c) | ((~b) & d)
                g = i
            } else if i < 32 {
                f = (d & b) | ((~d) & c)
                g = (5 * i + 1) % 16
            } else if i < 48 {
                f = b ^ c ^ d
                g = (3 * i + 5) % 16
            } else {
                f = c ^ (b | (~d))
                g = (7 * i) % 16
            }
            let acc = f &+ a &+ MD5_K[i] &+ m[g]
            a = d; d = c; c = b
            b = b &+ rotl32(acc, MD5_S[i])
        }
        a0 = a0 &+ a; b0 = b0 &+ b; c0 = c0 &+ c; d0 = d0 &+ d
        off += 64
    }

    var out = [UInt8]()
    out.reserveCapacity(16)
    for word in [a0, b0, c0, d0] {
        out.append(UInt8(word & 0xFF))
        out.append(UInt8((word >> 8) & 0xFF))
        out.append(UInt8((word >> 16) & 0xFF))
        out.append(UInt8((word >> 24) & 0xFF))
    }
    return hexLower(out)
}

let CRC32_TABLE: [UInt32] = {
    var t = [UInt32](repeating: 0, count: 256)
    for i in 0..<256 {
        var crc = UInt32(i)
        for _ in 0..<8 {
            if (crc & 1) != 0 {
                crc = (crc >> 1) ^ 0xEDB88320
            } else {
                crc >>= 1
            }
        }
        t[i] = crc
    }
    return t
}()

func crc32IEEE(_ data: [UInt8]) -> UInt32 {
    var crc: UInt32 = 0xFFFF_FFFF
    for b in data {
        let idx = Int((crc ^ UInt32(b)) & 0xFF)
        crc = (crc >> 8) ^ CRC32_TABLE[idx]
    }
    return ~crc
}

func appendU16LE(_ out: inout [UInt8], _ v: UInt16) {
    out.append(UInt8(v & 0xFF))
    out.append(UInt8((v >> 8) & 0xFF))
}

func appendU32LE(_ out: inout [UInt8], _ v: UInt32) {
    out.append(UInt8(v & 0xFF))
    out.append(UInt8((v >> 8) & 0xFF))
    out.append(UInt8((v >> 16) & 0xFF))
    out.append(UInt8((v >> 24) & 0xFF))
}

func readU16LE(_ b: [UInt8], _ off: Int) -> UInt16 {
    UInt16(b[off]) | (UInt16(b[off + 1]) << 8)
}

func readU32LE(_ b: [UInt8], _ off: Int) -> UInt32 {
    UInt32(b[off]) | (UInt32(b[off + 1]) << 8) | (UInt32(b[off + 2]) << 16) | (UInt32(b[off + 3]) << 24)
}

func buildDeterministicStoredZip(_ files: [String: [UInt8]]) -> [UInt8] {
    let fixedTime: UInt16 = 0x0000
    let fixedDate: UInt16 = UInt16(((2026 - 1980) << 9) | (1 << 5) | 1)
    let unixExtAttr: UInt32 = 0o100644 << 16

    var out = [UInt8]()
    var central = [UInt8]()
    for name in files.keys.sorted() {
        guard let payload = files[name] else { continue }
        let nameBytes = Array(name.utf8)
        let crc = crc32IEEE(payload)
        let size = UInt32(payload.count)
        let localOffset = UInt32(out.count)

        appendU32LE(&out, 0x04034B50)
        appendU16LE(&out, 20)
        appendU16LE(&out, 0x0800)
        appendU16LE(&out, 0)
        appendU16LE(&out, fixedTime)
        appendU16LE(&out, fixedDate)
        appendU32LE(&out, crc)
        appendU32LE(&out, size)
        appendU32LE(&out, size)
        appendU16LE(&out, UInt16(nameBytes.count))
        appendU16LE(&out, 0)
        out.append(contentsOf: nameBytes)
        out.append(contentsOf: payload)

        appendU32LE(&central, 0x02014B50)
        appendU16LE(&central, (3 << 8) | 20)
        appendU16LE(&central, 20)
        appendU16LE(&central, 0x0800)
        appendU16LE(&central, 0)
        appendU16LE(&central, fixedTime)
        appendU16LE(&central, fixedDate)
        appendU32LE(&central, crc)
        appendU32LE(&central, size)
        appendU32LE(&central, size)
        appendU16LE(&central, UInt16(nameBytes.count))
        appendU16LE(&central, 0)
        appendU16LE(&central, 0)
        appendU16LE(&central, 0)
        appendU16LE(&central, 0)
        appendU32LE(&central, unixExtAttr)
        appendU32LE(&central, localOffset)
        central.append(contentsOf: nameBytes)
    }
    let cdOffset = UInt32(out.count)
    let cdSize = UInt32(central.count)
    let count = UInt16(files.count)
    out.append(contentsOf: central)
    appendU32LE(&out, 0x06054B50)
    appendU16LE(&out, 0)
    appendU16LE(&out, 0)
    appendU16LE(&out, count)
    appendU16LE(&out, count)
    appendU32LE(&out, cdSize)
    appendU32LE(&out, cdOffset)
    appendU16LE(&out, 0)
    return out
}

struct ZenodoError: Error, Sendable {
    let message: String
    init(_ message: String) { self.message = message }
}

func validateStoredHexagonZip(_ zipBytes: [UInt8]) throws -> [String] {
    if zipBytes.count < 22 { throw ZenodoError("ZIP too short (< 22 bytes)") }
    let eocdPos = zipBytes.count - 22
    if readU32LE(zipBytes, eocdPos) != 0x06054B50 { throw ZenodoError("Missing ZIP EOCD signature") }
    let totalEntries = Int(readU16LE(zipBytes, eocdPos + 10))
    let cdSize = Int(readU32LE(zipBytes, eocdPos + 12))
    let cdOffset = Int(readU32LE(zipBytes, eocdPos + 16))
    if cdOffset + cdSize != eocdPos { throw ZenodoError("ZIP central directory bounds mismatch") }

    let forbiddenExts = [".bbl", ".aux", ".blg", ".out", ".toc", ".fls", ".fdb_latexmk", ".synctex", ".gz", ".tar", ".zip", ".svg", ".lean"]
    var names = [String]()
    var seen = Set<String>()
    var pos = cdOffset
    for _ in 0..<totalEntries {
        if pos + 46 > eocdPos { throw ZenodoError("Truncated ZIP central directory header") }
        if readU32LE(zipBytes, pos) != 0x02014B50 { throw ZenodoError("Invalid ZIP CD signature") }
        let method = readU16LE(zipBytes, pos + 10)
        let crc = readU32LE(zipBytes, pos + 16)
        let compSz = Int(readU32LE(zipBytes, pos + 20))
        let nameLen = Int(readU16LE(zipBytes, pos + 28))
        let extraLen = Int(readU16LE(zipBytes, pos + 30))
        let commentLen = Int(readU16LE(zipBytes, pos + 32))
        let localOff = Int(readU32LE(zipBytes, pos + 42))
        if extraLen != 0 || commentLen != 0 { throw ZenodoError("Non-empty ZIP extra/comment forbidden") }
        let nameEnd = pos + 46 + nameLen
        if nameEnd > eocdPos { throw ZenodoError("ZIP member name out of bounds") }
        let name = String(decoding: zipBytes[(pos + 46)..<nameEnd], as: UTF8.self)
        if name.hasPrefix("/") || name.contains("..") || name.contains("__MACOSX") || name.hasSuffix(".DS_Store") {
            throw ZenodoError("Forbidden ZIP member path: \(name)")
        }
        let low = name.lowercased()
        for ext in forbiddenExts {
            if low.hasSuffix(ext) { throw ZenodoError("Forbidden Hexagon ZIP extension in member: \(name)") }
        }
        if !seen.insert(name).inserted { throw ZenodoError("Duplicate ZIP member: \(name)") }
        if method == 0 {
            let payloadStart = localOff + 30 + nameLen
            if payloadStart + compSz > cdOffset { throw ZenodoError("ZIP local payload out of bounds for \(name)") }
            let slice = Array(zipBytes[payloadStart..<(payloadStart + compSz)])
            if crc32IEEE(slice) != crc { throw ZenodoError("ZIP CRC-32 mismatch for \(name)") }
        }
        names.append(name)
        pos = nameEnd
    }
    if pos != eocdPos { throw ZenodoError("Trailing bytes in ZIP central directory") }
    return names
}

// MARK: - RFC 8259 JSON Parser & Python-Parity Canonical Serializer

indirect enum JsonVal: Sendable {
    case null
    case bool(Bool)
    case int(Int64)
    case double(Double)
    case str(String)
    case arr([JsonVal])
    case obj([String: JsonVal])

    func get(_ key: String) -> JsonVal? {
        if case .obj(let m) = self { return m[key] }
        return nil
    }

    func asStr() throws -> String {
        if case .str(let s) = self { return s }
        throw ZenodoError("Expected JSON string")
    }

    func asOptStr() throws -> String? {
        switch self {
        case .null: return nil
        case .str(let s): return s
        default: throw ZenodoError("Expected JSON string or null")
        }
    }

    func asOptInt() throws -> Int64? {
        switch self {
        case .null: return nil
        case .int(let n): return n
        default: throw ZenodoError("Expected JSON integer or null")
        }
    }

    func asArr() throws -> [JsonVal] {
        if case .arr(let a) = self { return a }
        throw ZenodoError("Expected JSON array")
    }

    func toCanonicalJson() -> String {
        var out = ""
        writeCanonical(&out)
        return out
    }

    private func writeCanonical(_ out: inout String) {
        switch self {
        case .null: out += "null"
        case .bool(let b): out += b ? "true" : "false"
        case .int(let n): out += String(n)
        case .double(let d): out += String(d)
        case .str(let s): writeJsonString(s, &out)
        case .arr(let items):
            out.append("[")
            for (i, item) in items.enumerated() {
                if i > 0 { out += ", " }
                item.writeCanonical(&out)
            }
            out.append("]")
        case .obj(let map):
            out.append("{")
            let keys = map.keys.sorted()
            for (i, k) in keys.enumerated() {
                if i > 0 { out += ", " }
                writeJsonString(k, &out)
                out += ": "
                if let v = map[k] { v.writeCanonical(&out) }
            }
            out.append("}")
        }
    }
}

func writeJsonString(_ s: String, _ out: inout String) {
    out.append("\"")
    for scalar in s.unicodeScalars {
        switch scalar.value {
        case 0x22: out += "\\\""
        case 0x5C: out += "\\\\"
        case 0x08: out += "\\b"
        case 0x0C: out += "\\f"
        case 0x0A: out += "\\n"
        case 0x0D: out += "\\r"
        case 0x09: out += "\\t"
        case 0..<0x20:
            let h = String(scalar.value, radix: 16)
            out += "\\u" + String(repeating: "0", count: max(0, 4 - h.count)) + h
        default:
            out.unicodeScalars.append(scalar)
        }
    }
    out.append("\"")
}

struct JsonParser {
    let bytes: [UInt8]
    var pos: Int = 0

    mutating func skipWs() {
        while pos < bytes.count {
            let b = bytes[pos]
            if b == 0x20 || b == 0x09 || b == 0x0D || b == 0x0A { pos += 1 } else { break }
        }
    }

    mutating func parseVal() throws -> JsonVal {
        skipWs()
        guard pos < bytes.count else { throw ZenodoError("Unexpected EOF in JSON") }
        switch bytes[pos] {
        case 0x7B: return try parseObj()
        case 0x5B: return try parseArr()
        case 0x22: return .str(try parseStr())
        case 0x74: return try expectLit([0x74, 0x72, 0x75, 0x65], .bool(true))
        case 0x66: return try expectLit([0x66, 0x61, 0x6C, 0x73, 0x65], .bool(false))
        case 0x6E: return try expectLit([0x6E, 0x75, 0x6C, 0x6C], .null)
        case 0x2D, 0x30...0x39: return try parseNum()
        default: throw ZenodoError("Unexpected JSON byte at \(pos)")
        }
    }

    mutating func expectLit(_ lit: [UInt8], _ val: JsonVal) throws -> JsonVal {
        guard pos + lit.count <= bytes.count else { throw ZenodoError("Truncated JSON literal") }
        for i in 0..<lit.count {
            if bytes[pos + i] != lit[i] { throw ZenodoError("Invalid JSON literal at \(pos)") }
        }
        pos += lit.count
        return val
    }

    mutating func parseObj() throws -> JsonVal {
        pos += 1
        var map = [String: JsonVal]()
        skipWs()
        if pos < bytes.count && bytes[pos] == 0x7D { pos += 1; return .obj(map) }
        while true {
            skipWs()
            guard pos < bytes.count && bytes[pos] == 0x22 else { throw ZenodoError("Expected string key at \(pos)") }
            let k = try parseStr()
            skipWs()
            guard pos < bytes.count && bytes[pos] == 0x3A else { throw ZenodoError("Expected ':' at \(pos)") }
            pos += 1
            let v = try parseVal()
            map[k] = v
            skipWs()
            guard pos < bytes.count else { throw ZenodoError("Unterminated JSON object") }
            if bytes[pos] == 0x2C { pos += 1 }
            else if bytes[pos] == 0x7D { pos += 1; break }
            else { throw ZenodoError("Expected ',' or '}' at \(pos)") }
        }
        return .obj(map)
    }

    mutating func parseArr() throws -> JsonVal {
        pos += 1
        var items = [JsonVal]()
        skipWs()
        if pos < bytes.count && bytes[pos] == 0x5D { pos += 1; return .arr(items) }
        while true {
            items.append(try parseVal())
            skipWs()
            guard pos < bytes.count else { throw ZenodoError("Unterminated JSON array") }
            if bytes[pos] == 0x2C { pos += 1 }
            else if bytes[pos] == 0x5D { pos += 1; break }
            else { throw ZenodoError("Expected ',' or ']' at \(pos)") }
        }
        return .arr(items)
    }

    mutating func parseHex4() throws -> UInt32 {
        guard pos + 4 <= bytes.count else { throw ZenodoError("Truncated \\uXXXX escape") }
        let s = String(decoding: bytes[pos..<(pos + 4)], as: UTF8.self)
        guard let v = UInt32(s, radix: 16) else { throw ZenodoError("Invalid hex \\u\(s)") }
        pos += 4
        return v
    }

    mutating func parseStr() throws -> String {
        pos += 1
        var out = [UInt8]()
        while pos < bytes.count {
            let b = bytes[pos]
            if b == 0x22 { pos += 1; return String(decoding: out, as: UTF8.self) }
            if b == 0x5C {
                pos += 1
                guard pos < bytes.count else { throw ZenodoError("Truncated escape") }
                let esc = bytes[pos]
                pos += 1
                switch esc {
                case 0x22: out.append(0x22)
                case 0x5C: out.append(0x5C)
                case 0x2F: out.append(0x2F)
                case 0x62: out.append(0x08)
                case 0x66: out.append(0x0C)
                case 0x6E: out.append(0x0A)
                case 0x72: out.append(0x0D)
                case 0x74: out.append(0x09)
                case 0x75:
                    var cp = try parseHex4()
                    if cp >= 0xD800 && cp <= 0xDBFF {
                        guard pos + 2 <= bytes.count && bytes[pos] == 0x5C && bytes[pos + 1] == 0x75 else {
                            throw ZenodoError("Unpaired high surrogate")
                        }
                        pos += 2
                        let low = try parseHex4()
                        guard low >= 0xDC00 && low <= 0xDFFF else { throw ZenodoError("Invalid low surrogate") }
                        cp = 0x10000 + (((cp - 0xD800) << 10) | (low - 0xDC00))
                    }
                    guard let sc = UnicodeScalar(cp) else { throw ZenodoError("Invalid Unicode scalar") }
                    out.append(contentsOf: String(sc).utf8)
                default: throw ZenodoError("Invalid JSON escape")
                }
                continue
            }
            out.append(b)
            pos += 1
        }
        throw ZenodoError("Unterminated JSON string")
    }

    mutating func parseNum() throws -> JsonVal {
        let start = pos
        if pos < bytes.count && bytes[pos] == 0x2D { pos += 1 }
        while pos < bytes.count && bytes[pos] >= 0x30 && bytes[pos] <= 0x39 { pos += 1 }
        var isFloat = false
        if pos < bytes.count && bytes[pos] == 0x2E {
            isFloat = true; pos += 1
            while pos < bytes.count && bytes[pos] >= 0x30 && bytes[pos] <= 0x39 { pos += 1 }
        }
        if pos < bytes.count && (bytes[pos] == 0x65 || bytes[pos] == 0x45) {
            isFloat = true; pos += 1
            if pos < bytes.count && (bytes[pos] == 0x2B || bytes[pos] == 0x2D) { pos += 1 }
            while pos < bytes.count && bytes[pos] >= 0x30 && bytes[pos] <= 0x39 { pos += 1 }
        }
        let s = String(decoding: bytes[start..<pos], as: UTF8.self)
        if isFloat {
            guard let d = Double(s) else { throw ZenodoError("Invalid float \(s)") }
            return .double(d)
        } else {
            guard let n = Int64(s) else { throw ZenodoError("Invalid int \(s)") }
            return .int(n)
        }
    }
}

func parseJson(_ bytes: [UInt8]) throws -> JsonVal {
    var p = JsonParser(bytes: bytes)
    let v = try p.parseVal()
    p.skipWs()
    if p.pos != p.bytes.count { throw ZenodoError("Trailing bytes in JSON") }
    return v
}

// MARK: - LaTeX-to-DataCite-UTF-8 Compiler (Exact Byte Parity Across All 19 Papers)

@inline(__always)
func isAsciiAlpha(_ b: UInt8) -> Bool {
    (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A)
}

@inline(__always)
func isAsciiDigit(_ b: UInt8) -> Bool {
    b >= 0x30 && b <= 0x39
}

@inline(__always)
func isAsciiAlnum(_ b: UInt8) -> Bool {
    isAsciiAlpha(b) || isAsciiDigit(b)
}

@inline(__always)
func isAsciiSpace(_ b: UInt8) -> Bool {
    b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D || b == 0x0B || b == 0x0C
}

func bytesMatchAt(_ hay: [UInt8], _ pos: Int, _ pat: [UInt8]) -> Bool {
    if pos + pat.count > hay.count { return false }
    for i in 0..<pat.count {
        if hay[pos + i] != pat[i] { return false }
    }
    return true
}

func stripTexComments(_ tex: String) -> String {
    var outLines = [String]()
    for rawLine in tex.split(separator: "\n", omittingEmptySubsequences: false) {
        let lineStr = rawLine.hasSuffix("\r") ? String(rawLine.dropLast()) : String(rawLine)
        let b = Array(lineStr.utf8)
        var cut = b.count
        var i = 0
        while i < b.count {
            if b[i] == 0x25 && (i == 0 || b[i - 1] != 0x5C) {
                cut = i; break
            }
            i += 1
        }
        outLines.append(String(decoding: b[0..<cut], as: UTF8.self))
    }
    return outLines.joined(separator: "\n")
}

func replaceBracedCmd(_ text: String, _ cmd: String, keepArg: Int, nArgs: Int) -> String {
    let b = Array(text.utf8)
    let tok = Array(("\\" + cmd).utf8)
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x5C && bytesMatchAt(b, i, tok) {
            let endCmd = i + tok.count
            if endCmd < n && isAsciiAlpha(b[endCmd]) {
                out.append(contentsOf: b[i..<endCmd])
                i = endCmd
                continue
            }
            var j = endCmd
            while j < n && (b[j] == 0x20 || b[j] == 0x09) { j += 1 }
            if j < n && b[j] == 0x5B {
                var depth = 1; j += 1
                while j < n && depth > 0 {
                    if b[j] == 0x5B { depth += 1 }
                    else if b[j] == 0x5D { depth -= 1 }
                    j += 1
                }
            }
            var args = [[UInt8]]()
            var ok = true
            for _ in 0..<nArgs {
                while j < n && (b[j] == 0x20 || b[j] == 0x09) { j += 1 }
                if j >= n || b[j] != 0x7B { ok = false; break }
                var depth = 1; j += 1
                let startArg = j
                while j < n && depth > 0 {
                    if b[j] == 0x5C && j + 1 < n { j += 2; continue }
                    if b[j] == 0x7B { depth += 1 }
                    else if b[j] == 0x7D { depth -= 1 }
                    j += 1
                }
                if depth != 0 { ok = false; break }
                args.append(Array(b[startArg..<(j - 1)]))
            }
            if !ok {
                out.append(contentsOf: b[i..<endCmd])
                i = endCmd
                continue
            }
            if keepArg >= 1 && keepArg <= args.count {
                out.append(contentsOf: args[keepArg - 1])
            }
            i = j
            continue
        }
        out.append(b[i])
        i += 1
    }
    return String(decoding: out, as: UTF8.self)
}

func stripParentheticalRefs(_ s: String) -> String {
    let prefixes: [[UInt8]] = ["Theorem", "Proposition", "Lemma", "Corollary", "Section", "Remark"].map { Array($0.utf8) }
    let refTok = Array("\\ref{".utf8)
    let eqrefTok = Array("\\eqref{".utf8)
    let b = Array(s.utf8)
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x28 {
            var j = i + 1
            while j < n && isAsciiSpace(b[j]) { j += 1 }
            var matchedKw = false
            for kw in prefixes {
                if bytesMatchAt(b, j, kw) { j += kw.count; matchedKw = true; break }
            }
            if matchedKw {
                let wsStart = j
                while j < n && (b[j] == 0x7E || isAsciiSpace(b[j])) { j += 1 }
                if j > wsStart {
                    let off: Int?
                    if bytesMatchAt(b, j, refTok) { off = 5 }
                    else if bytesMatchAt(b, j, eqrefTok) { off = 7 }
                    else { off = nil }
                    if let o = off {
                        var k = j + o
                        while k < n && b[k] != 0x7D { k += 1 }
                        if k < n && b[k] == 0x7D {
                            k += 1
                            while k < n && isAsciiSpace(b[k]) { k += 1 }
                            if k < n && b[k] == 0x29 {
                                i = k + 1
                                continue
                            }
                        }
                    }
                }
            }
        }
        out.append(b[i])
        i += 1
    }
    return String(decoding: out, as: UTF8.self)
}

func replaceBareRefs(_ s: String) -> String {
    let b = Array(s.utf8)
    let n = b.count
    let refTok = Array("\\ref{".utf8)
    let eqrefTok = Array("\\eqref{".utf8)
    let rep = Array("(see manuscript)".utf8)
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        let off: Int?
        if b[i] == 0x5C && bytesMatchAt(b, i, refTok) { off = 5 }
        else if b[i] == 0x5C && bytesMatchAt(b, i, eqrefTok) { off = 7 }
        else { off = nil }
        if let o = off {
            var k = i + o
            while k < n && b[k] != 0x7D { k += 1 }
            if k < n && b[k] == 0x7D {
                out.append(contentsOf: rep)
                i = k + 1
                continue
            }
        }
        out.append(b[i])
        i += 1
    }
    return String(decoding: out, as: UTF8.self)
}

func replaceMacroWord(_ b: [UInt8], _ mac: [UInt8], _ rep: [UInt8]) -> [UInt8] {
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x5C && bytesMatchAt(b, i + 1, mac) {
            let end = i + 1 + mac.count
            if end == n || !isAsciiAlpha(b[end]) {
                out.append(contentsOf: rep)
                i = end
                continue
            }
        }
        out.append(b[i])
        i += 1
    }
    return out
}

func replaceNotMacro(_ b: [UInt8], _ mac: [UInt8], _ rep: [UInt8]) -> [UInt8] {
    let notTok = Array("\\not".utf8)
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x5C && bytesMatchAt(b, i, notTok) {
            var j = i + 4
            while j < n && isAsciiSpace(b[j]) { j += 1 }
            if j < n && b[j] == 0x5C && bytesMatchAt(b, j + 1, mac) {
                let end = j + 1 + mac.count
                if end == n || !isAsciiAlpha(b[end]) {
                    out.append(contentsOf: rep)
                    i = end
                    continue
                }
            }
        }
        out.append(b[i])
        i += 1
    }
    return out
}

func replaceSqrtBytes(_ b: [UInt8]) -> [UInt8] {
    let sqrtTok = Array("\\sqrt".utf8)
    let sqrtBrace = Array("\\sqrt{".utf8)
    let openRep = Array("sqrt(".utf8)
    let n = b.count
    var tmp = [UInt8]()
    tmp.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x5C && bytesMatchAt(b, i, sqrtTok) {
            var j = i + 5
            while j < n && isAsciiSpace(b[j]) { j += 1 }
            if j < n && isAsciiDigit(b[j]) {
                tmp.append(contentsOf: openRep)
                tmp.append(b[j])
                tmp.append(0x29)
                i = j + 1
                continue
            }
        }
        tmp.append(b[i])
        i += 1
    }
    var cur = tmp
    for _ in 0..<2 {
        var next = [UInt8]()
        next.reserveCapacity(cur.count)
        let m = cur.count
        var k = 0
        while k < m {
            if cur[k] == 0x5C && bytesMatchAt(cur, k, sqrtBrace) {
                let start = k + 6
                var p = start
                while p < m && cur[p] != 0x7B && cur[p] != 0x7D { p += 1 }
                if p < m && cur[p] == 0x7D && p > start {
                    next.append(contentsOf: openRep)
                    next.append(contentsOf: cur[start..<p])
                    next.append(0x29)
                    k = p + 1
                    continue
                }
            }
            next.append(cur[k])
            k += 1
        }
        cur = next
    }
    return cur
}

func replaceTwoArgBytes(_ b: [UInt8], _ prefixes: [[UInt8]], _ aPre: [UInt8], _ mid: [UInt8], _ bPost: [UInt8]) -> [UInt8] {
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        var plen: Int? = nil
        if b[i] == 0x5C {
            for p in prefixes {
                if bytesMatchAt(b, i, p) { plen = p.count; break }
            }
        }
        if let pl = plen {
            let aStart = i + pl
            var aEnd = aStart
            while aEnd < n && b[aEnd] != 0x7D { aEnd += 1 }
            if aEnd < n && aEnd > aStart && aEnd + 1 < n && b[aEnd + 1] == 0x7B {
                let bStart = aEnd + 2
                var bEnd = bStart
                while bEnd < n && b[bEnd] != 0x7D { bEnd += 1 }
                if bEnd < n && bEnd > bStart {
                    out.append(contentsOf: aPre)
                    out.append(contentsOf: b[aStart..<aEnd])
                    out.append(contentsOf: mid)
                    out.append(contentsOf: b[bStart..<bEnd])
                    out.append(contentsOf: bPost)
                    i = bEnd + 1
                    continue
                }
            }
        }
        out.append(b[i])
        i += 1
    }
    return out
}

func replaceFracTwoDigitsBytes(_ b: [UInt8]) -> [UInt8] {
    let f1 = Array("\\frac".utf8), f2 = Array("\\tfrac".utf8), f3 = Array("\\dfrac".utf8)
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        var pl: Int? = nil
        if b[i] == 0x5C {
            if bytesMatchAt(b, i, f1) { pl = 5 }
            else if bytesMatchAt(b, i, f2) || bytesMatchAt(b, i, f3) { pl = 6 }
        }
        if let plen = pl {
            var j = i + plen
            while j < n && isAsciiSpace(b[j]) { j += 1 }
            if j + 1 < n && isAsciiDigit(b[j]) && isAsciiDigit(b[j + 1]) {
                out.append(b[j]); out.append(0x2F); out.append(b[j + 1])
                i = j + 2
                continue
            }
        }
        out.append(b[i])
        i += 1
    }
    return out
}

func replaceTildeCharBytes(_ b: [UInt8]) -> [UInt8] {
    let tok = Array("\\tilde".utf8)
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x5C && bytesMatchAt(b, i, tok) {
            var j = i + 6
            while j < n && isAsciiSpace(b[j]) { j += 1 }
            if j < n && isAsciiAlpha(b[j]) {
                out.append(b[j])
                i = j + 1
                continue
            }
        }
        out.append(b[i])
        i += 1
    }
    return out
}

func replacePmodBytes(_ b: [UInt8]) -> [UInt8] {
    let tok = Array("\\pmod".utf8)
    let modPre = Array(" (mod ".utf8)
    let n = b.count
    var cur = [UInt8]()
    cur.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x5C && bytesMatchAt(b, i, tok) {
            var j = i + 5
            while j < n && isAsciiSpace(b[j]) { j += 1 }
            if j < n && b[j] == 0x7B {
                let s = j + 1
                var e = s
                while e < n && b[e] != 0x7D { e += 1 }
                if e < n && e > s {
                    cur.append(contentsOf: modPre)
                    cur.append(contentsOf: b[s..<e])
                    cur.append(0x29)
                    i = e + 1
                    continue
                }
            }
        }
        cur.append(b[i])
        i += 1
    }
    var out = [UInt8]()
    out.reserveCapacity(cur.count)
    let n2 = cur.count
    var k = 0
    while k < n2 {
        if cur[k] == 0x5C && bytesMatchAt(cur, k, tok) {
            var j = k + 5
            let wsStart = j
            while j < n2 && isAsciiSpace(cur[j]) { j += 1 }
            if j > wsStart {
                let tokStart = j
                while j < n2 && (isAsciiAlnum(cur[j]) || cur[j] == 0x5E || cur[j] == 0x5F || cur[j] == 0x28 || cur[j] == 0x29) {
                    j += 1
                }
                if j > tokStart {
                    out.append(contentsOf: modPre)
                    out.append(contentsOf: cur[tokStart..<j])
                    out.append(0x29)
                    k = j
                    continue
                }
            }
        }
        out.append(cur[k])
        k += 1
    }
    return out
}

func replaceBackslashWsBytes(_ b: [UInt8]) -> [UInt8] {
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == 0x5C && i + 1 < n && isAsciiSpace(b[i + 1]) {
            var j = i + 1
            while j < n && isAsciiSpace(b[j]) { j += 1 }
            out.append(0x20)
            i = j
            continue
        }
        out.append(b[i])
        i += 1
    }
    return out
}

func replaceExactBytes(_ b: [UInt8], _ pat: [UInt8], _ rep: [UInt8]) -> [UInt8] {
    guard !pat.isEmpty else { return b }
    let n = b.count
    var out = [UInt8]()
    out.reserveCapacity(n)
    var i = 0
    while i < n {
        if b[i] == pat[0] && bytesMatchAt(b, i, pat) {
            out.append(contentsOf: rep)
            i += pat.count
        } else {
            out.append(b[i])
            i += 1
        }
    }
    return out
}

func normalizeParagraph(_ para: String) -> String {
    var collapsed = [UInt8]()
    var inWs = false
    for b in para.utf8 {
        if isAsciiSpace(b) {
            if !inWs && !collapsed.isEmpty { collapsed.append(0x20) }
            inWs = true
        } else {
            collapsed.append(b)
            inWs = false
        }
    }
    while let last = collapsed.last, last == 0x20 { collapsed.removeLast() }

    var step1 = [UInt8]()
    step1.reserveCapacity(collapsed.count)
    var i = 0
    while i < collapsed.count {
        if collapsed[i] == 0x20 && i + 1 < collapsed.count {
            let nxt = collapsed[i + 1]
            if nxt == 0x2C || nxt == 0x2E || nxt == 0x3B || nxt == 0x3A || nxt == 0x29 {
                i += 1
                continue
            }
        }
        step1.append(collapsed[i])
        i += 1
    }

    var step2 = [UInt8]()
    step2.reserveCapacity(step1.count)
    var j = 0
    while j < step1.count {
        step2.append(step1[j])
        if step1[j] == 0x28 {
            while j + 1 < step1.count && step1[j + 1] == 0x20 { j += 1 }
        }
        j += 1
    }
    return String(decoding: step2, as: UTF8.self)
}

func cleanLatexToPlain(_ raw: String) -> String {
    var s = stripTexComments(raw)
    s = replaceBracedCmd(s, "texorpdfstring", keepArg: 2, nArgs: 2)
    s = replaceBracedCmd(s, "cite", keepArg: 0, nArgs: 1)
    s = replaceBracedCmd(s, "label", keepArg: 0, nArgs: 1)
    s = stripParentheticalRefs(s)
    s = replaceBareRefs(s)

    for cmd in [
        "textbf", "emph", "textit", "texttt", "mathrm", "operatorname",
        "mathcal", "mathbb", "mathfrak", "text", "textnormal",
        "tilde", "widetilde", "hat", "widehat", "bar", "overline", "vec", "mathbf",
    ] {
        s = replaceBracedCmd(s, cmd, keepArg: 1, nArgs: 1)
    }

    var b = Array(s.utf8)
    for (pat, rep) in [
        ("\\'e", "é"), ("\\'E", "É"), ("\\'a", "á"), ("\\'o", "ó"), ("\\'c", "ć"),
        ("\\`e", "è"), ("\\\"o", "ö"), ("\\\"u", "ü"), ("\\\"a", "ä"),
        ("\\H{o}", "ő"), ("\\v{C}", "Č"), ("\\v{c}", "č"), ("\\v{S}", "Š"), ("\\v{s}", "š"),
    ] {
        b = replaceExactBytes(b, Array(pat.utf8), Array(rep.utf8))
    }
    b = replaceExactBytes(b, Array("~".utf8), Array(" ".utf8))
    b = replaceExactBytes(b, Array("---".utf8), Array(" — ".utf8))
    b = replaceExactBytes(b, Array("--".utf8), Array("–".utf8))

    for (mac, rep) in [
        ("gamma", "γ"), ("zeta", "ζ"), ("pi", "π"), ("lambda", "λ"), ("delta", "δ"),
        ("sigma", "σ"), ("rho", "ρ"), ("beta", "β"), ("alpha", "α"), ("tau", "τ"),
        ("chi", "χ"), ("mu", "μ"), ("nu", "ν"), ("xi", "ξ"), ("kappa", "κ"),
        ("eta", "η"), ("theta", "θ"), ("phi", "φ"), ("varphi", "φ"), ("psi", "ψ"),
        ("omega", "ω"), ("varepsilon", "ε"), ("epsilon", "ε"), ("nabla", "∇"),
        ("Delta", "Δ"), ("Gamma", "Γ"), ("Lambda", "Λ"), ("Omega", "Ω"), ("Phi", "Φ"),
        ("Psi", "Ψ"), ("Theta", "Θ"), ("Sigma", "Σ"), ("Pi", "Π"),
        ("infty", "∞"), ("times", "×"), ("cdot", "·"), ("pm", "±"), ("mp", "∓"),
        ("le", "≤"), ("leq", "≤"), ("ge", "≥"), ("geq", "≥"), ("ne", "≠"), ("neq", "≠"),
        ("lesssim", "≲"), ("gtrsim", "≳"), ("approx", "≈"), ("sim", "~"), ("simeq", "≃"), ("asymp", "≍"),
    ] {
        b = replaceMacroWord(b, Array(mac.utf8), Array(rep.utf8))
    }

    b = replaceNotMacro(b, Array("cong".utf8), Array("≇".utf8))
    b = replaceMacroWord(b, Array("cong".utf8), Array("≅".utf8))
    b = replaceNotMacro(b, Array("equiv".utf8), Array("≢".utf8))
    b = replaceMacroWord(b, Array("equiv".utf8), Array("≡".utf8))

    for (mac, rep) in [
        ("to", "→"), ("rightarrow", "→"), ("Rightarrow", "⇒"), ("leftrightarrow", "↔"), ("mapsto", "↦"),
    ] {
        b = replaceMacroWord(b, Array(mac.utf8), Array(rep.utf8))
    }

    b = replaceNotMacro(b, Array("subset".utf8), Array("⊄".utf8))
    for (mac, rep) in [
        ("subsetneq", "⊊"), ("subset", "⊂"), ("subseteq", "⊆"),
        ("supsetneq", "⊋"), ("supset", "⊃"), ("supseteq", "⊇"),
        ("setminus", " ∖ "), ("partial", "∂"), ("ell", "ℓ"),
    ] {
        b = replaceMacroWord(b, Array(mac.utf8), Array(rep.utf8))
    }

    b = replaceNotMacro(b, Array("in".utf8), Array("∉".utf8))
    for (mac, rep) in [("in", "∈"), ("notin", "∉"), ("forall", "∀"), ("exists", "∃")] {
        b = replaceMacroWord(b, Array(mac.utf8), Array(rep.utf8))
    }

    b = replaceNotMacro(b, Array("mid".utf8), Array("∤".utf8))
    for (mac, rep) in [
        ("mid", "|"), ("nmid", "∤"), ("parallel", "∥"), ("perp", "⊥"),
        ("cap", "∩"), ("cup", "∪"), ("varnothing", "∅"), ("oplus", " ⊕ "),
        ("wedge", "∧"), ("vee", "∨"), ("langle", "⟨"), ("rangle", "⟩"),
        ("lceil", "⌈"), ("rceil", "⌉"), ("lfloor", "⌊"), ("rfloor", "⌋"),
    ] {
        b = replaceMacroWord(b, Array(mac.utf8), Array(rep.utf8))
    }

    b = replaceNotMacro(b, Array("twoheadrightarrow".utf8), Array("↛".utf8))
    for (mac, rep) in [
        ("twoheadrightarrow", "↠"), ("circ", "°"), ("dagger", "†"),
        ("rtimes", "⋊"), ("ltimes", "⋉"), ("wr", " ≀ "),
        ("ldots", "..."), ("dots", "..."), ("cdots", "···"),
        ("Q", "Q"), ("Z", "Z"), ("R", "R"), ("N", "N"), ("C", "C"), ("F", "F"),
        ("UTT", "UTT"), ("GP", "GP"), ("SU", "SU"), ("Dic", "Dic"), ("AGL", "AGL"),
        ("PSL", "PSL"), ("PGL", "PGL"), ("SL", "SL"), ("Aut", "Aut"), ("Ein", "Ein"),
        ("TV", "TV"), ("JS", "JS"), ("frP", "P"), ("frQ", "Q"), ("frp", "p"), ("frq", "q"),
        ("Ocal", "O"), ("calO", "O"), ("calC", "C"), ("calE", "E"), ("calM", "M"), ("calS", "S"),
        ("Gal", "Gal"), ("Ad", "Ad"), ("Cay", "Cay"), ("Ram", "Ram"),
        ("dgon", "dgon"), ("gon", "gon"), ("sn", "sn"), ("ker", "ker"), ("dim", "dim"),
        ("deg", "deg"), ("sgn", "sgn"), ("liminf", "lim inf"), ("limsup", "lim sup"),
        ("lim", "lim"), ("inf", "inf"), ("sup", "sup"), ("sum", "∑"), ("prod", "∏"), ("int", "∫"),
    ] {
        b = replaceMacroWord(b, Array(mac.utf8), Array(rep.utf8))
    }

    b = replaceSqrtBytes(b)
    b = replaceTwoArgBytes(b, [Array("\\binom{".utf8)], Array("C(".utf8), Array(",".utf8), Array(")".utf8))
    b = replaceTwoArgBytes(b, [Array("\\frac{".utf8), Array("\\tfrac{".utf8), Array("\\dfrac{".utf8)], Array("(".utf8), Array(")/(".utf8), Array(")".utf8))
    b = replaceFracTwoDigitsBytes(b)
    b = replaceTildeCharBytes(b)

    for (mac, rep) in [
        ("ln", "ln"), ("log", "log"), ("exp", "exp"), ("cosh", "cosh"), ("sinh", "sinh"), ("tanh", "tanh"),
        ("cos", "cos"), ("sin", "sin"), ("sech", "sech"), ("max", "max"), ("min", "min"),
        ("det", "det"), ("tr", "tr"), ("Tr", "Tr"), ("iff", " ⇔ "), ("gcd", "gcd"), ("lcm", "lcm"), ("bmod", " mod "),
    ] {
        b = replaceMacroWord(b, Array(mac.utf8), Array(rep.utf8))
    }

    b = replacePmodBytes(b)
    for sp in ["\\qquad", "\\quad", "\\left", "\\right", "\\,", "\\;", "\\:", "\\!"] {
        b = replaceExactBytes(b, Array(sp.utf8), [0x20])
    }
    b = replaceExactBytes(b, Array("\\|".utf8), Array("‖".utf8))
    b = replaceExactBytes(b, Array("\\{".utf8), [0x00, 0x4C, 0x42, 0x00])
    b = replaceExactBytes(b, Array("\\}".utf8), [0x00, 0x52, 0x42, 0x00])
    b = replaceExactBytes(b, Array("\\_".utf8), [0x5F])
    b = replaceExactBytes(b, Array("\\%".utf8), [0x25])
    b = replaceExactBytes(b, Array("\\&".utf8), [0x26])
    b = replaceExactBytes(b, Array("\\#".utf8), [0x23])
    b = replaceBackslashWsBytes(b)

    b = replaceExactBytes(b, [0x24], [])
    b = replaceExactBytes(b, Array("``".utf8), [0x22])
    b = replaceExactBytes(b, Array("''".utf8), [0x22])
    b = replaceExactBytes(b, [0x7B], [])
    b = replaceExactBytes(b, [0x7D], [])
    b = replaceExactBytes(b, [0x00, 0x4C, 0x42, 0x00], [0x7B])
    b = replaceExactBytes(b, [0x00, 0x52, 0x42, 0x00], [0x7D])

    let decoded = String(decoding: b, as: UTF8.self).trimmingCharacters(in: .whitespacesAndNewlines)
    var paragraphs = [String]()
    var curPara = ""
    var blankSeen = false
    for rawLine in decoded.split(separator: "\n", omittingEmptySubsequences: false) {
        let trimmed = rawLine.trimmingCharacters(in: .whitespacesAndNewlines)
        if trimmed.isEmpty {
            if !curPara.isEmpty { blankSeen = true }
        } else {
            if blankSeen {
                let norm = normalizeParagraph(curPara)
                if !norm.isEmpty { paragraphs.append(norm) }
                curPara = ""
                blankSeen = false
            }
            if !curPara.isEmpty { curPara += " " }
            curPara += String(rawLine)
        }
    }
    if !curPara.isEmpty {
        let norm = normalizeParagraph(curPara)
        if !norm.isEmpty { paragraphs.append(norm) }
    }
    return paragraphs.joined(separator: "\n\n")
}

func htmlEscape(_ text: String) -> String {
    var out = ""
    out.reserveCapacity(text.utf8.count + 16)
    for sc in text.unicodeScalars {
        switch sc {
        case "&": out += "&amp;"
        case "<": out += "&lt;"
        case ">": out += "&gt;"
        case "\"": out += "&quot;"
        case "'": out += "&#x27;"
        default: out.unicodeScalars.append(sc)
        }
    }
    return out
}

func extractCleanAbstractHtml(_ tex: String, _ name: String) throws -> (String, String) {
    guard let sRange = tex.range(of: "\\begin{abstract}") else {
        throw ZenodoError("Missing \\begin{abstract} in \(name)")
    }
    guard let eRange = tex.range(of: "\\end{abstract}", range: sRange.upperBound..<tex.endIndex) else {
        throw ZenodoError("Missing \\end{abstract} in \(name)")
    }
    let plain = cleanLatexToPlain(String(tex[sRange.upperBound..<eRange.lowerBound]))
    if plain.count < 120 { throw ZenodoError("Extracted abstract unexpectedly short (\(plain.count) chars) in \(name)") }
    if plain.contains("\\") { throw ZenodoError("Leaked raw LaTeX macro in cleaned abstract of \(name)") }
    let pb = Array(plain.utf8)
    for i in 0..<pb.count {
        if pb[i] == 0x5F && (i == 0 || isAsciiSpace(pb[i - 1]) || pb[i - 1] == 0x28) && i + 1 < pb.count && isAsciiAlnum(pb[i + 1]) {
            throw ZenodoError("Orphaned subscript in \(name)")
        }
    }
    let htmlDesc = plain.components(separatedBy: "\n\n").map { "<p>\(htmlEscape($0))</p>" }.joined(separator: "\n")
    return (plain, htmlDesc)
}

func extractReferencedFigures(_ tex: String) -> [String] {
    let clean = stripTexComments(tex)
    let b = Array(clean.utf8)
    let tok = Array("\\includegraphics".utf8)
    var refs = [String]()
    var i = 0
    while i < b.count {
        if b[i] == 0x5C && bytesMatchAt(b, i, tok) {
            var j = i + tok.count
            if j < b.count && b[j] == 0x5B {
                while j < b.count && b[j] != 0x5D { j += 1 }
                if j < b.count { j += 1 }
            }
            if j < b.count && b[j] == 0x7B {
                let s = j + 1
                var e = s
                while e < b.count && b[e] != 0x7D { e += 1 }
                if e < b.count {
                    var target = String(decoding: b[s..<e], as: UTF8.self).trimmingCharacters(in: .whitespacesAndNewlines)
                    if !target.contains(".") { target += ".pdf" }
                    if !target.isEmpty && !refs.contains(target) { refs.append(target) }
                    i = e + 1
                    continue
                }
            }
            i = j
            continue
        }
        i += 1
    }
    return refs
}

// MARK: - Registry, PDF Cleanliness, Bundle Policy & TOCTOU Sealed Plan

let MAX_SINGLE_FILE_BYTES = 100 * 1024 * 1024
let MAX_TOTAL_BUNDLE_BYTES = 250 * 1024 * 1024

enum BundlePolicy: String, Sendable {
    case triad = "triad"
    case pdfOnly = "pdf-only"

    var expectedFileCount: Int { self == .triad ? 3 : 1 }
}

struct RepoMeta: Sendable {
    var githubUrl: String
    var latestReleaseTag: String
    var versionDoi: String
}

struct PaperEntry: Sendable {
    var slug: String
    var paperId: String
    var title: String
    var author: String
    var version: String
    var publicationDate: String
    var msc2020: String
    var keywords: [String]
    var texPath: String
    var pdfPath: String
    var arxivTarPath: String
    var hexagonZipName: String
    var repoSubpath: String
    var hexagonUrl: String?
    var palomarId: String?
    var palomarUrl: String?
    var taucetiUrls: [String]
    var taucetiUrl: String?
    var zenodoVersionDoi: String?
    var zenodoDepositionId: Int64?
    var crossLinkSlugs: [String]
}

struct ZenodoRegistry: Sendable {
    var schemaVersion: String
    var registrySha256: String
    var repoMeta: RepoMeta
    var papers: [PaperEntry]
}

struct SealedFile: Sendable {
    var filename: String
    var diskSource: URL?
    var bytes: [UInt8]
    var size: Int
    var sha256: String
    var md5: String
    var fnv64: UInt64
}

struct SealedUploadPlan: Sendable {
    var slug: String
    var paperId: String
    var version: String
    var policy: BundlePolicy
    var registrySha256: String
    var metadataJson: String
    var payloadFnv64: UInt64
    var files: [SealedFile]
    var totalBytes: Int
    var planSha256: String

    func verifyNoMidrunMutation(registryPath: URL) throws {
        let curRegData = try Data(contentsOf: registryPath)
        let curRegSha = sha256Hex(Array(curRegData))
        if curRegSha != registrySha256 {
            throw ZenodoError("E_REGISTRY_DRIFT: registry mutated mid-run")
        }
        for f in files {
            if let src = f.diskSource {
                let liveData = try Data(contentsOf: src)
                let liveBytes = Array(liveData)
                let liveSha = sha256Hex(liveBytes)
                if liveBytes.count != f.size || liveSha != f.sha256 {
                    throw ZenodoError("E_MIDRUN_MUTATION: file '\(f.filename)' changed mid-run")
                }
            }
        }
    }
}

func loadRegistry(at path: URL) throws -> ZenodoRegistry {
    let raw = Array(try Data(contentsOf: path))
    let regSha = sha256Hex(raw)
    let root = try parseJson(raw)
    guard let schema = try root.get("schema_version")?.asStr(), schema == "1.0.0" else {
        throw ZenodoError("Unsupported or missing schema_version")
    }
    guard let rm = root.get("morpheus_repo_archive") else { throw ZenodoError("Missing morpheus_repo_archive") }
    let repoMeta = RepoMeta(
        githubUrl: try rm.get("github_url")?.asStr() ?? "",
        latestReleaseTag: try rm.get("latest_release_tag")?.asStr() ?? "",
        versionDoi: try rm.get("version_doi")?.asOptStr() ?? ""
    )
    let pArr = try root.get("papers")?.asArr() ?? []
    var papers = [PaperEntry]()
    for item in pArr {
        let kws = try (item.get("keywords")?.asArr() ?? []).compactMap { v -> String? in
            let s = try v.asStr().trimmingCharacters(in: .whitespacesAndNewlines)
            return s.isEmpty ? nil : s
        }
        let tcUrls = try (item.get("tauceti_urls")?.asArr() ?? []).compactMap { v -> String? in
            let s = try v.asStr().trimmingCharacters(in: .whitespacesAndNewlines)
            return s.isEmpty ? nil : s
        }
        let clSlugs = try (item.get("cross_link_slugs")?.asArr() ?? []).map { try $0.asStr() }
        papers.append(PaperEntry(
            slug: try item.get("slug")?.asStr() ?? "",
            paperId: try item.get("paper_id")?.asStr() ?? "",
            title: try item.get("title")?.asStr() ?? "",
            author: try item.get("author")?.asStr() ?? "",
            version: try item.get("version")?.asStr() ?? "",
            publicationDate: try item.get("publication_date")?.asStr() ?? "",
            msc2020: try item.get("msc_2020")?.asStr() ?? "",
            keywords: kws,
            texPath: try item.get("tex_path")?.asStr() ?? "",
            pdfPath: try item.get("pdf_path")?.asStr() ?? "",
            arxivTarPath: try item.get("arxiv_tar_path")?.asStr() ?? "",
            hexagonZipName: try item.get("hexagon_zip_name")?.asStr() ?? "",
            repoSubpath: try item.get("repo_subpath")?.asStr() ?? "",
            hexagonUrl: try item.get("hexagon_url")?.asOptStr(),
            palomarId: try item.get("palomar_id")?.asOptStr(),
            palomarUrl: try item.get("palomar_url")?.asOptStr(),
            taucetiUrls: tcUrls,
            taucetiUrl: try item.get("tauceti_url")?.asOptStr(),
            zenodoVersionDoi: try item.get("zenodo_version_doi")?.asOptStr(),
            zenodoDepositionId: try item.get("zenodo_deposition_id")?.asOptInt(),
            crossLinkSlugs: clSlugs
        ))
    }
    return ZenodoRegistry(schemaVersion: schema, registrySha256: regSha, repoMeta: repoMeta, papers: papers)
}

func isValidDoi(_ s: String) -> Bool {
    guard s.hasPrefix("10.") else { return false }
    let rest = String(s.dropFirst(3))
    guard let slash = rest.firstIndex(of: "/") else { return false }
    let pref = Array(rest[..<slash].utf8)
    let suf = Array(rest[rest.index(after: slash)...].utf8)
    guard pref.count >= 4 && pref.count <= 9 && pref.allSatisfy(isAsciiDigit) else { return false }
    guard !suf.isEmpty else { return false }
    return suf.allSatisfy { b in
        isAsciiAlnum(b) || b == 0x2D || b == 0x2E || b == 0x5F || b == 0x3B || b == 0x28 || b == 0x29 || b == 0x2F || b == 0x3A
    }
}

func isValidIsoDate(_ s: String) -> Bool {
    let b = Array(s.utf8)
    return b.count == 10
        && b[0..<4].allSatisfy(isAsciiDigit) && b[4] == 0x2D
        && b[5..<7].allSatisfy(isAsciiDigit) && b[7] == 0x2D
        && b[8..<10].allSatisfy(isAsciiDigit)
}

func isValidSemverTag(_ s: String) -> Bool {
    guard s.hasPrefix("v") else { return false }
    let parts = s.dropFirst().split(separator: ".", omittingEmptySubsequences: false)
    return parts.count == 3 && parts.allSatisfy { !$0.isEmpty && Array($0.utf8).allSatisfy(isAsciiDigit) }
}

func isValidPalomarId(_ s: String) -> Bool {
    guard s.hasPrefix("PALOMAR-") else { return false }
    let b = Array(s.dropFirst(8).utf8)
    return b.count == 17
        && b[0..<4].allSatisfy(isAsciiDigit) && b[4] == 0x2D
        && b[5..<7].allSatisfy(isAsciiDigit) && b[7] == 0x2D
        && b[8..<10].allSatisfy(isAsciiDigit) && b[10] == 0x2D
        && b[11..<17].allSatisfy(isAsciiDigit)
}

func extractPalomarUrlId(_ url: String) -> String? {
    let pref = "https://palomar-registry.org/entry.html?id="
    guard url.hasPrefix(pref) else { return nil }
    let rest = String(url.dropFirst(pref.count))
    let id: String
    let tail: String?
    if let amp = rest.firstIndex(of: "&") {
        id = String(rest[..<amp])
        tail = String(rest[amp...])
    } else {
        id = rest
        tail = nil
    }
    guard isValidPalomarId(id) else { return nil }
    if let t = tail {
        guard t.hasPrefix("&version=") else { return nil }
        let ver = Array(t.dropFirst(9).utf8)
        guard !ver.isEmpty && ver.allSatisfy(isAsciiDigit) else { return nil }
    }
    return id
}

func containsAiAuthor(_ author: String) -> Bool {
    let low = author.lowercased()
    for tok in ["gemini", "grok", "claude", "chatgpt", "copilot", "gpt-", "gpt4", "gpt5"] {
        if low.contains(tok) { return true }
    }
    return false
}

func buildZenodoMetadata(root: URL, entry: PaperEntry, repoMeta: RepoMeta, allPapers: [PaperEntry]) throws -> JsonVal {
    let slug = entry.slug
    let title = entry.title.trimmingCharacters(in: .whitespacesAndNewlines)
    let author = entry.author.trimmingCharacters(in: .whitespacesAndNewlines)
    let version = entry.version.trimmingCharacters(in: .whitespacesAndNewlines)
    let pubDate = entry.publicationDate.trimmingCharacters(in: .whitespacesAndNewlines)
    let msc = entry.msc2020.trimmingCharacters(in: .whitespacesAndNewlines)

    if title.isEmpty || title.contains("\\") { throw ZenodoError("\(slug): invalid or raw-LaTeX title") }
    if (author != "Ergentics" && author != "Ashton Wilson") || containsAiAuthor(author) {
        throw ZenodoError("\(slug): sole human authorship violated: \(author)")
    }
    if !isValidIsoDate(pubDate) { throw ZenodoError("\(slug): invalid ISO publication_date: \(pubDate)") }
    if entry.keywords.isEmpty { throw ZenodoError("\(slug): empty keywords") }
    if entry.keywords.count > 10 { throw ZenodoError("\(slug): keywords exceed 10-tag cap") }

    let texUrl = root.appendingPathComponent(entry.texPath)
    let texStr = try String(contentsOf: texUrl, encoding: .utf8)
    let (_, descHtml) = try extractCleanAbstractHtml(texStr, entry.texPath)

    let repoDoi = repoMeta.versionDoi.trimmingCharacters(in: .whitespacesAndNewlines)
    if !isValidDoi(repoDoi) { throw ZenodoError("Invalid Morpheus repo DOI: \(repoDoi)") }
    var ghUrl = repoMeta.githubUrl
    while ghUrl.hasSuffix("/") { ghUrl.removeLast() }
    let relTag = repoMeta.latestReleaseTag.trimmingCharacters(in: .whitespacesAndNewlines)
    if !isValidSemverTag(relTag) { throw ZenodoError("Invalid Morpheus release tag: \(relTag)") }
    var subpath = entry.repoSubpath
    while subpath.hasPrefix("/") { subpath.removeFirst() }
    while subpath.hasSuffix("/") { subpath.removeLast() }

    var palomarPair: (String, String)? = nil
    if (entry.palomarId == nil) != (entry.palomarUrl == nil) {
        throw ZenodoError("\(slug): palomar_id and palomar_url mismatch")
    }
    if let pidRaw = entry.palomarId, let purlRaw = entry.palomarUrl {
        let pid = pidRaw.trimmingCharacters(in: .whitespacesAndNewlines)
        let purl = purlRaw.trimmingCharacters(in: .whitespacesAndNewlines)
        if !isValidPalomarId(pid) || extractPalomarUrlId(purl) != pid {
            throw ZenodoError("\(slug): invalid or mismatched palomar_url for \(pid)")
        }
        palomarPair = (pid, purl)
    }

    var related = [JsonVal]()
    var seenRel = Set<String>()
    func addRel(_ identifier: String, _ relation: String, _ resourceType: String, _ scheme: String) {
        guard !identifier.isEmpty else { return }
        let key = relation + "\u{0000}" + identifier
        if seenRel.insert(key).inserted {
            related.append(.obj([
                "identifier": .str(identifier),
                "relation": .str(relation),
                "resource_type": .str(resourceType),
                "scheme": .str(scheme),
            ]))
        }
    }

    addRel(repoDoi, "isSupplementedBy", "software", "doi")
    addRel("\(ghUrl)/tree/\(relTag)/\(subpath)", "isSupplementedBy", "software", "url")
    if let hexUrl = entry.hexagonUrl { addRel(hexUrl.trimmingCharacters(in: .whitespacesAndNewlines), "isIdenticalTo", "publication-preprint", "url") }
    if let (_, purl) = palomarPair { addRel(purl, "isSupplementedBy", "software", "url") }
    for tc in entry.taucetiUrls { addRel(tc.trimmingCharacters(in: .whitespacesAndNewlines), "isSupplementedBy", "software", "url") }
    if let tc = entry.taucetiUrl { addRel(tc.trimmingCharacters(in: .whitespacesAndNewlines), "isSupplementedBy", "software", "url") }
    for cslug in entry.crossLinkSlugs {
        if let comp = allPapers.first(where: { $0.slug == cslug }) {
            if let cdoi = comp.zenodoVersionDoi?.trimmingCharacters(in: .whitespacesAndNewlines), isValidDoi(cdoi) {
                addRel(cdoi, "references", "publication-preprint", "doi")
            } else if let chex = comp.hexagonUrl?.trimmingCharacters(in: .whitespacesAndNewlines), !chex.isEmpty {
                addRel(chex, "references", "publication-preprint", "url")
            }
        }
    }

    let palomarNote = palomarPair.map { " Palomar Registry Mathlib4 formalization: \($0.0) (\($0.1))." } ?? ""
    let notes: String
    if author == "Ashton Wilson" {
        notes = "Part of the Morpheus research program (\(entry.paperId), \(ghUrl)). Copyright (c) 2026 Ergentics, LLC. All rights reserved. MSC 2020: \(msc). Code, formal proofs, calibration data, and SHA-256 provenance archive: https://doi.org/\(repoDoi).\(palomarNote)"
    } else {
        notes = "Part of the open-source Morpheus research program (\(entry.paperId), \(ghUrl)). MSC 2020: \(msc). Code, formal proofs, calibration data, and SHA-256 provenance archive: https://doi.org/\(repoDoi) (Code Model: MIT; Paper & Data Model: CC BY 4.0).\(palomarNote)"
    }

    return .obj([
        "metadata": .obj([
            "title": .str(title),
            "upload_type": .str("publication"),
            "publication_type": .str("preprint"),
            "publication_date": .str(pubDate),
            "description": .str(descHtml),
            "creators": .arr([.obj(["name": .str(author)])]),
            "access_right": .str("open"),
            "license": .str("cc-by-4.0"),
            "version": .str(version),
            "language": .str("eng"),
            "keywords": .arr(entry.keywords.map { .str($0) }),
            "notes": .str(notes),
            "related_identifiers": .arr(related),
        ])
    ])
}

let LEGACY_DUP1_ZIPS: Set<String> = [
    "triadic-wreath-nauru-hexagon.zip",
    "triadic-3adic-frontier-hexagon.zip",
    "arithmetic-frontiers-closure-hexagon.zip",
    "realquad-x02116-deg8-hexagon.zip",
    "triadic-open-frontiers-hexagon.zip",
    "even-primitive-octic-closure-hexagon.zip",
    "euler-mascheroni-frontier-hexagon.zip",
    "complete-deg8-nauru-closure-hexagon.zip",
]

let PDF_FORBIDDEN_TOKENS: [[UInt8]] = [
    "/JavaScript", "/JS ", "/JS(", "/JS<", "/OpenAction", "/AA ", "/AA<<",
    "/Launch", "/RichMedia", "/EmbeddedFile", "/XFA", "/SubmitForm", "/ImportData", "/GoToR",
].map { Array($0.utf8) }

let PDF_UNIQUE_KEYS: Set<[UInt8]> = Set([
    "Producer", "Creator", "Author", "Title", "Subject", "Keywords",
    "CreationDate", "ModDate", "Trapped", "Type", "Pages", "Root", "Info",
].map { Array($0.utf8) })

func detectDuplicatePdfDictKeys(_ payload: [UInt8]) -> Int {
    let n = payload.count
    var dupCount = 0
    var i = 0
    while i + 3 < n {
        if payload[i] == 0x3C && payload[i + 1] == 0x3C {
            let start = i + 2
            var j = start
            var valid = false
            while j + 1 < n {
                if payload[j] == 0x3C || (payload[j] == 0x3E && payload[j + 1] != 0x3E) { break }
                if payload[j] == 0x3E && payload[j + 1] == 0x3E { valid = true; break }
                j += 1
            }
            if valid {
                var cleaned = [UInt8]()
                cleaned.reserveCapacity(j - start)
                var k = start
                while k < j {
                    if payload[k] == 0x28 {
                        k += 1
                        while k < j && payload[k] != 0x29 {
                            if payload[k] == 0x5C && k + 1 < j { k += 2 } else { k += 1 }
                        }
                        if k < j { k += 1 }
                        cleaned.append(0x28); cleaned.append(0x29)
                    } else {
                        cleaned.append(payload[k]); k += 1
                    }
                }
                var counts = [[UInt8]: Int]()
                var m = 0
                while m < cleaned.count {
                    if cleaned[m] == 0x2F {
                        let ks = m + 1
                        var ke = ks
                        while ke < cleaned.count && (isAsciiAlnum(cleaned[ke]) || cleaned[ke] == 0x5F || cleaned[ke] == 0x2E || cleaned[ke] == 0x2B || cleaned[ke] == 0x2D) {
                            ke += 1
                        }
                        let key = Array(cleaned[ks..<ke])
                        if PDF_UNIQUE_KEYS.contains(key) {
                            counts[key, default: 0] += 1
                        }
                        m = ke
                    } else {
                        m += 1
                    }
                }
                for (_, cnt) in counts where cnt > 1 { dupCount += 1 }
                i = j + 2
                continue
            }
        }
        i += 1
    }
    return dupCount
}

func inspectPdfCleanliness(_ payload: [UInt8], name: String, maxDupKeys: Int) throws {
    let header = Array("%PDF-".utf8)
    let homeTok = Array("/home/".utf8)
    let usersTok = Array("/Users/".utf8)
    let fileScheme = Array("file:".utf8)
    let tripleSlash = Array("///".utf8)
    let winTok = Array(":\\Users\\".utf8)
    guard bytesMatchAt(payload, 0, header) else { throw ZenodoError("Invalid PDF header in \(name)") }
    let n = payload.count
    for i in 0..<n {
        switch payload[i] {
        case 0x2F:
            if bytesMatchAt(payload, i, homeTok) || bytesMatchAt(payload, i, usersTok) {
                throw ZenodoError("Local path leak in \(name)")
            }
            for tok in PDF_FORBIDDEN_TOKENS {
                if bytesMatchAt(payload, i, tok) {
                    throw ZenodoError("Forbidden active PDF token in \(name)")
                }
            }
        case 0x66:
            if bytesMatchAt(payload, i, fileScheme) && bytesMatchAt(payload, i + 5, tripleSlash) {
                throw ZenodoError("Local file URI leak in \(name)")
            }
        case 0x3A:
            if bytesMatchAt(payload, i, winTok) { throw ZenodoError("Windows local path leak in \(name)") }
        case 0x3C:
            if i + 3 < n && (payload[i + 1] | 0x20) == 0x73 && (payload[i + 2] | 0x20) == 0x76 && (payload[i + 3] | 0x20) == 0x67 {
                throw ZenodoError("Embedded SVG markup inside PDF \(name)")
            }
        default:
            break
        }
    }
    let dups = detectDuplicatePdfDictKeys(payload)
    if dups > maxDupKeys {
        throw ZenodoError("Duplicate PDF dictionary keys (\(dups) > \(maxDupKeys)) in \(name)")
    }
}

func standaloneTexName(_ fname: String) -> String {
    switch fname {
    case "piece1_propulsion_hardware.tex": return "propulsion_hardware_guidance.tex"
    case "piece2_smallbody_crtbp.tex": return "smallbody_crtbp_manifolds_tag.tex"
    case "piece3_nullcone_tuft_hagedorn.tex": return "nullcone_hopf_hagedorn.tex"
    default: return fname
    }
}

func makeSealedFile(filename: String, diskSource: URL?, bytes: [UInt8]) throws -> SealedFile {
    if filename.isEmpty || filename.contains("/") || filename.contains("\\") || filename.contains("..") {
        throw ZenodoError("E_BUNDLE_POLICY_VIOLATION: invalid filename '\(filename)'")
    }
    if bytes.isEmpty { throw ZenodoError("E_BUNDLE_POLICY_VIOLATION: empty 0-byte file '\(filename)'") }
    if bytes.count > MAX_SINGLE_FILE_BYTES { throw ZenodoError("E_BUNDLE_POLICY_VIOLATION: oversized file '\(filename)'") }
    return SealedFile(
        filename: filename,
        diskSource: diskSource,
        bytes: bytes,
        size: bytes.count,
        sha256: sha256Hex(bytes),
        md5: wireMd5Hex(bytes),
        fnv64: fnv1a64Bytes(bytes)
    )
}

func finalizeSealedPlan(
    slug: String,
    paperId: String,
    version: String,
    policy: BundlePolicy,
    registrySha256: String,
    metadataJson: String,
    payloadFnv64: UInt64,
    files: [SealedFile]
) throws -> SealedUploadPlan {
    if files.count != policy.expectedFileCount {
        throw ZenodoError("E_BUNDLE_POLICY_VIOLATION: policy '\(policy.rawValue)' requires \(policy.expectedFileCount) file(s), got \(files.count)")
    }
    var seen = Set<String>()
    var totalBytes = 0
    var manifest = "slug=\(slug)\nversion=\(version)\npolicy=\(policy.rawValue)\nreg=\(registrySha256)\npayload=\(hex16(payloadFnv64))\n"
    for f in files {
        if f.bytes.isEmpty { throw ZenodoError("E_BUNDLE_POLICY_VIOLATION: empty file '\(f.filename)'") }
        if !seen.insert(f.filename).inserted {
            throw ZenodoError("E_BUNDLE_POLICY_VIOLATION: duplicate staged filename '\(f.filename)'")
        }
        totalBytes += f.size
        manifest += "file=\(f.filename) size=\(f.size) sha256=\(f.sha256) md5=\(f.md5)\n"
    }
    if totalBytes > MAX_TOTAL_BUNDLE_BYTES {
        throw ZenodoError("E_BUNDLE_POLICY_VIOLATION: total bytes exceed ceiling")
    }
    return SealedUploadPlan(
        slug: slug,
        paperId: paperId,
        version: version,
        policy: policy,
        registrySha256: registrySha256,
        metadataJson: metadataJson,
        payloadFnv64: payloadFnv64,
        files: files,
        totalBytes: totalBytes,
        planSha256: sha256Hex(Array(manifest.utf8))
    )
}

func sealUploadPlan(root: URL, reg: ZenodoRegistry, entry: PaperEntry, policy: BundlePolicy) throws -> SealedUploadPlan {
    let payloadVal = try buildZenodoMetadata(root: root, entry: entry, repoMeta: reg.repoMeta, allPapers: reg.papers)
    let metadataJson = payloadVal.toCanonicalJson()
    let payloadFnv64 = fnv1a64String(metadataJson)

    let pdfUrl = root.appendingPathComponent(entry.pdfPath)
    let pdfBytes = Array(try Data(contentsOf: pdfUrl))
    let maxDup = LEGACY_DUP1_ZIPS.contains(entry.hexagonZipName) ? 1 : 0
    try inspectPdfCleanliness(pdfBytes, name: entry.pdfPath, maxDupKeys: maxDup)

    var files = [try makeSealedFile(filename: pdfUrl.lastPathComponent, diskSource: pdfUrl, bytes: pdfBytes)]

    if policy == .triad {
        let tarUrl = root.appendingPathComponent(entry.arxivTarPath)
        let tarBytes = Array(try Data(contentsOf: tarUrl))
        let tarName = tarUrl.lastPathComponent
        guard tarName.hasSuffix("-arxiv.tar.gz") else { throw ZenodoError("Unexpected tarball \(tarName)") }
        let expectedHex = String(tarName.dropLast("-arxiv.tar.gz".count)) + "-hexagon.zip"
        if expectedHex != entry.hexagonZipName { throw ZenodoError("hexagon_zip_name mismatch for \(entry.slug)") }
        files.append(try makeSealedFile(filename: tarName, diskSource: tarUrl, bytes: tarBytes))

        let texUrl = root.appendingPathComponent(entry.texPath)
        let paperDir = texUrl.deletingLastPathComponent()
        let bibUrl = paperDir.appendingPathComponent("references.bib")
        let texBytes = Array(try Data(contentsOf: texUrl))
        let bibBytes = Array(try Data(contentsOf: bibUrl))
        let texStr = String(decoding: texBytes, as: UTF8.self)
        var zipMembers: [String: [UInt8]] = [
            standaloneTexName(texUrl.lastPathComponent): texBytes,
            "references.bib": bibBytes,
        ]
        for figRel in extractReferencedFigures(texStr) {
            let figUrl = paperDir.appendingPathComponent(figRel)
            zipMembers[figRel] = Array(try Data(contentsOf: figUrl))
        }
        let zipBytes = buildDeterministicStoredZip(zipMembers)
        _ = try validateStoredHexagonZip(zipBytes)
        files.append(try makeSealedFile(filename: entry.hexagonZipName, diskSource: nil, bytes: zipBytes))
    }

    return try finalizeSealedPlan(
        slug: entry.slug,
        paperId: entry.paperId,
        version: entry.version,
        policy: policy,
        registrySha256: reg.registrySha256,
        metadataJson: metadataJson,
        payloadFnv64: payloadFnv64,
        files: files
    )
}

// MARK: - Fail-Loud Transport FSM, Secret Sanitizer & Offline Mock Transport

let TRANSIENT_HTTP_CODES: Set<Int> = [429, 500, 502, 503, 504]

func sanitizeZenodoText(_ text: String, secretToken: String = "", maxLen: Int = 450) -> String {
    var s = text
    if !secretToken.isEmpty { s = s.replacingOccurrences(of: secretToken, with: "[REDACTED]") }
    var b = Array(s.utf8)
    // Redact access_token=
    let atTok = Array("access_token=".utf8)
    let redTok = Array("[REDACTED]".utf8)
    var out1 = [UInt8]()
    var i = 0
    while i < b.count {
        if bytesMatchAt(b, i, atTok) {
            out1.append(contentsOf: atTok)
            out1.append(contentsOf: redTok)
            i += atTok.count
            while i < b.count && !isAsciiSpace(b[i]) && b[i] != 0x26 && b[i] != 0x22 && b[i] != 0x27 { i += 1 }
            continue
        }
        out1.append(b[i]); i += 1
    }
    // Redact Bearer <token>
    let bTok = Array("Bearer".utf8)
    let bRed = Array("Bearer [REDACTED]".utf8)
    var out2 = [UInt8]()
    var j = 0
    while j < out1.count {
        if bytesMatchAt(out1, j, bTok) && j + 6 < out1.count && isAsciiSpace(out1[j + 6]) {
            out2.append(contentsOf: bRed)
            var k = j + 6
            while k < out1.count && isAsciiSpace(out1[k]) { k += 1 }
            while k < out1.count && (isAsciiAlnum(out1[k]) || out1[k] == 0x2E || out1[k] == 0x5F || out1[k] == 0x2D) { k += 1 }
            j = k
            continue
        }
        out2.append(out1[j]); j += 1
    }
    // Strip ?query
    var out3 = [UInt8]()
    var m = 0
    while m < out2.count {
        if out2[m] == 0x3F {
            m += 1
            while m < out2.count && !isAsciiSpace(out2[m]) && out2[m] != 0x22 && out2[m] != 0x27 && out2[m] != 0x29 { m += 1 }
            continue
        }
        out3.append(out2[m]); m += 1
    }
    b = out3
    var flat = [UInt8]()
    var prevWs = false
    for ch in b {
        if isAsciiSpace(ch) {
            if !prevWs && !flat.isEmpty { flat.append(0x20) }
            prevWs = true
        } else {
            flat.append(ch); prevWs = false
        }
    }
    while let last = flat.last, last == 0x20 { flat.removeLast() }
    let res = String(decoding: flat, as: UTF8.self)
    if res.count > maxLen && maxLen >= 3 {
        return String(res.prefix(maxLen - 3)) + "..."
    }
    return res
}

enum HttpMethod: String, Sendable {
    case get = "GET", post = "POST", put = "PUT", delete = "DELETE"
    var isMutatingPost: Bool { self == .post }
}

struct TransportPolicy: Sendable {
    let postMaxAttempts: Int
    let retryIdempotent: Bool
    let idempotentMaxAttempts: Int

    static let strictFailLoud = TransportPolicy(postMaxAttempts: 1, retryIdempotent: false, idempotentMaxAttempts: 1)

    static func idempotentRetryOnly(_ maxAttempts: Int) throws -> TransportPolicy {
        let p = TransportPolicy(postMaxAttempts: 1, retryIdempotent: true, idempotentMaxAttempts: maxAttempts)
        try p.validate()
        return p
    }

    func validate() throws {
        if postMaxAttempts != 1 {
            throw ZenodoError("E_POST_RETRY_FORBIDDEN: non-idempotent POST max_attempts must be strictly 1, got \(postMaxAttempts)")
        }
        if idempotentMaxAttempts < 1 || idempotentMaxAttempts > 4 {
            throw ZenodoError("Invalid idempotent_max_attempts: \(idempotentMaxAttempts)")
        }
    }

    func attemptsFor(_ method: HttpMethod) throws -> Int {
        try validate()
        if method.isMutatingPost { return 1 }
        return retryIdempotent ? idempotentMaxAttempts : 1
    }
}

enum TransportErr: Error, Sendable {
    case http(code: Int, body: String)
    case network(String)
    case proto(String)
}

struct HttpResp: Sendable {
    var status: Int
    var depId: Int64?
    var prereservedDoi: String?
    var bucketUrl: String?
    var checksum: String?
}

enum FsmState: Equatable, Sendable {
    case initState
    case planSealed
    case draftCreated(Int64)
    case metadataValidated(Int64)
    case completeDraft(Int64, String)
    case rolledBack(Int64)
    case haltedFailLoud
}

struct ExecutionReport: Sendable {
    var finalState: FsmState
    var postCalls: Int
    var putMetaCalls: Int
    var putFileCalls: Int
    var deleteCalls: Int
    var bytesUploaded: Int
    var retryWarnings: [String]
    var error: String?
}

final class MockZenodoTransport {
    var nextDepId: Int64
    var activeDrafts = [Int64: [String]]()
    var createdDraftsTotal: Int = 0
    var faultQueue = [(HttpMethod, String, TransportErr)]()
    var corruptMd5ForFile: String? = nil

    init(startDepId: Int64) { self.nextDepId = startDepId }

    func injectFault(_ method: HttpMethod, _ pathPrefix: String, _ err: TransportErr) {
        faultQueue.append((method, pathPrefix, err))
    }

    func send(_ method: HttpMethod, _ path: String, _ body: [UInt8]) throws -> HttpResp {
        if let first = faultQueue.first, first.0 == method && path.hasPrefix(first.1) {
            faultQueue.removeFirst()
            throw first.2
        }
        switch method {
        case .post where path == "/deposit/depositions":
            let id = nextDepId
            nextDepId += 1
            createdDraftsTotal += 1
            activeDrafts[id] = []
            return HttpResp(status: 201, depId: id, prereservedDoi: "10.5281/zenodo.\(id)", bucketUrl: "/files/bucket-\(id)", checksum: nil)
        case .put where path.hasPrefix("/deposit/depositions/"):
            let idStr = String(path.dropFirst("/deposit/depositions/".count))
            guard let id = Int64(idStr), activeDrafts[id] != nil else { throw TransportErr.http(code: 404, body: "Not found") }
            return HttpResp(status: 200, depId: id, prereservedDoi: "10.5281/zenodo.\(id)", bucketUrl: "/files/bucket-\(id)", checksum: nil)
        case .put where path.hasPrefix("/files/bucket-"):
            let rest = String(path.dropFirst("/files/bucket-".count))
            guard let slash = rest.firstIndex(of: "/"), let id = Int64(rest[..<slash]) else {
                throw TransportErr.proto("Bad bucket path")
            }
            let fname = String(rest[rest.index(after: slash)...])
            guard var list = activeDrafts[id] else { throw TransportErr.http(code: 404, body: "Bucket not found") }
            if !list.contains(fname) { list.append(fname); activeDrafts[id] = list }
            let md5 = (corruptMd5ForFile == fname) ? "00000000000000000000000000000000" : wireMd5Hex(body)
            return HttpResp(status: 200, depId: id, prereservedDoi: nil, bucketUrl: nil, checksum: "md5:\(md5)")
        case .delete where path.hasPrefix("/deposit/depositions/"):
            let idStr = String(path.dropFirst("/deposit/depositions/".count))
            if let id = Int64(idStr) { activeDrafts.removeValue(forKey: id) }
            return HttpResp(status: 204, depId: nil, prereservedDoi: nil, bucketUrl: nil, checksum: nil)
        default:
            throw TransportErr.proto("Unsupported mock request \(method.rawValue) \(path)")
        }
    }
}

struct TransportFsm {
    var state: FsmState = .initState
    let policy: TransportPolicy
    var postCalls = 0
    var putMetaCalls = 0
    var putFileCalls = 0
    var deleteCalls = 0
    var bytesUploaded = 0
    var retryWarnings = [String]()

    init(policy: TransportPolicy) throws {
        try policy.validate()
        self.policy = policy
    }

    func guardUploadOrder() throws -> Int64 {
        if case .metadataValidated(let id) = state { return id }
        throw ZenodoError("E_UPLOAD_BEFORE_METADATA: attempted file upload in state \(state)")
    }

    mutating func execute(_ transport: MockZenodoTransport, _ method: HttpMethod, _ path: String, _ body: [UInt8]) throws -> HttpResp {
        let maxAttempts = try policy.attemptsFor(method)
        for attempt in 1...maxAttempts {
            switch method {
            case .post: postCalls += 1
            case .put where path.hasPrefix("/deposit/depositions/"): putMetaCalls += 1
            case .put: putFileCalls += 1; bytesUploaded += body.count
            case .delete: deleteCalls += 1
            case .get: break
            }
            do {
                return try transport.send(method, path, body)
            } catch let TransportErr.http(code, errBody) {
                let retryable = !method.isMutatingPost && policy.retryIdempotent && TRANSIENT_HTTP_CODES.contains(code)
                if retryable && attempt < maxAttempts {
                    retryWarnings.append("WARN_IDEMPOTENT_RETRY attempt=\(attempt)/\(maxAttempts) method=\(method.rawValue) path=\(path) http=\(code)")
                    continue
                }
                let tag = method.isMutatingPost ? "E_POST_SINGLE_SHOT" : "E_HTTP_FAIL_LOUD"
                throw ZenodoError("\(tag): \(method.rawValue) \(path) HTTP \(code): \(sanitizeZenodoText(errBody, maxLen: 200))")
            } catch let TransportErr.network(msg) {
                let retryable = !method.isMutatingPost && policy.retryIdempotent
                if retryable && attempt < maxAttempts {
                    retryWarnings.append("WARN_IDEMPOTENT_RETRY attempt=\(attempt)/\(maxAttempts) method=\(method.rawValue) path=\(path) net=\(msg)")
                    continue
                }
                let tag = method.isMutatingPost ? "E_POST_SINGLE_SHOT" : "E_NET_FAIL_LOUD"
                throw ZenodoError("\(tag): \(method.rawValue) \(path) net: \(msg)")
            } catch let TransportErr.proto(msg) {
                throw ZenodoError("E_PROTOCOL: \(msg)")
            }
        }
        throw ZenodoError("E_RETRY_EXHAUSTED")
    }

    mutating func rollback(_ transport: MockZenodoTransport, _ depId: Int64) {
        _ = try? execute(transport, .delete, "/deposit/depositions/\(depId)", [])
        state = .rolledBack(depId)
    }

    mutating func runDraft(_ transport: MockZenodoTransport, plan: SealedUploadPlan) -> ExecutionReport {
        state = .planSealed
        let created: HttpResp
        do {
            created = try execute(transport, .post, "/deposit/depositions", Array("{}".utf8))
        } catch let e as ZenodoError {
            state = .haltedFailLoud
            return report(e.message)
        } catch {
            state = .haltedFailLoud
            return report("\(error)")
        }
        guard let depId = created.depId else {
            state = .haltedFailLoud
            return report("E_PROTOCOL: no dep_id")
        }
        let bucketUrl = created.bucketUrl ?? "/files/bucket-\(depId)"
        let initDoi = created.prereservedDoi ?? "10.5281/zenodo.\(depId)"
        state = .draftCreated(depId)

        let finalDoi: String
        do {
            let metaResp = try execute(transport, .put, "/deposit/depositions/\(depId)", Array(plan.metadataJson.utf8))
            finalDoi = metaResp.prereservedDoi ?? initDoi
        } catch let e as ZenodoError {
            rollback(transport, depId)
            return report(e.message)
        } catch {
            rollback(transport, depId)
            return report("\(error)")
        }
        state = .metadataValidated(depId)

        for f in plan.files {
            do {
                _ = try guardUploadOrder()
                let resp = try execute(transport, .put, "\(bucketUrl)/\(f.filename)", f.bytes)
                let expected = "md5:\(f.md5)"
                if let remoteChk = resp.checksum, remoteChk != expected {
                    rollback(transport, depId)
                    return report("E_WIRE_MD5_MISMATCH: \(f.filename) local \(expected) != remote \(remoteChk)")
                }
            } catch let e as ZenodoError {
                rollback(transport, depId)
                return report(e.message)
            } catch {
                rollback(transport, depId)
                return report("\(error)")
            }
        }
        state = .completeDraft(depId, finalDoi)
        return report(nil)
    }

    func report(_ error: String?) -> ExecutionReport {
        ExecutionReport(
            finalState: state,
            postCalls: postCalls,
            putMetaCalls: putMetaCalls,
            putFileCalls: putFileCalls,
            deleteCalls: deleteCalls,
            bytesUploaded: bytesUploaded,
            retryWarnings: retryWarnings,
            error: error
        )
    }
}

// MARK: - Self-Test (19 Papers + 18 Edge Traps E01-E18) & Benchmark

func findRepoRoot() throws -> URL {
    var cur = URL(fileURLWithPath: FileManager.default.currentDirectoryPath, isDirectory: true)
    for _ in 0..<8 {
        let probe = cur.appendingPathComponent("data/zenodo/paper_dois.json")
        if FileManager.default.fileExists(atPath: probe.path) { return cur }
        cur.deleteLastPathComponent()
    }
    throw ZenodoError("Could not locate repository root containing data/zenodo/paper_dois.json")
}

func splitmix64(_ x: UInt64) -> UInt64 {
    var z = x &+ 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) &* 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) &* 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

func run18EdgeTraps(root: URL, reg: ZenodoRegistry, samplePlan: SealedUploadPlan) throws -> Int {
    let res = try run18EdgeTrapsDetailed(root: root, reg: reg, samplePlan: samplePlan)
    return res.0
}

func run18EdgeTrapsDetailed(root: URL, reg: ZenodoRegistry, samplePlan: SealedUploadPlan) throws -> (Int, UInt64) {
    var caught = 0
    var state: UInt64 = 0x5A45_4E4F_444F_3138
    var acc: UInt64 = 0
    let base = reg.papers[0]

    func record(_ name: String, _ ok: Bool) {
        if ok {
            caught += 1
            state = splitmix64(state ^ fnv1a64String(name))
            acc ^= state
        }
    }

    func expectFail(_ name: String, _ fn: () throws -> Void) {
        var failed = false
        do { try fn() } catch { failed = true }
        record(name, failed)
    }

    // E01-E07
    var e01 = base; e01.author = "Ergentics and Gemini 4 Neon"
    expectFail("E01_AI_AUTHOR_REJECT") { _ = try buildZenodoMetadata(root: root, entry: e01, repoMeta: reg.repoMeta, allPapers: reg.papers) }
    var e02 = base; e02.title = "Title with \\texorpdfstring{$x$}{x} leak"
    expectFail("E02_TEXORPDFSTRING_LEAK_REJECT") { _ = try buildZenodoMetadata(root: root, entry: e02, repoMeta: reg.repoMeta, allPapers: reg.papers) }
    var e03 = base; e03.title = "Title with unmapped \\calX custom macro"
    expectFail("E03_UNMAPPED_MACRO_REJECT") { _ = try buildZenodoMetadata(root: root, entry: e03, repoMeta: reg.repoMeta, allPapers: reg.papers) }
    var e04 = base; e04.publicationDate = "November 2026"
    expectFail("E04_INVALID_ISO_DATE_REJECT") { _ = try buildZenodoMetadata(root: root, entry: e04, repoMeta: reg.repoMeta, allPapers: reg.papers) }
    var e05 = base; e05.keywords = (0..<11).map { "tag-\($0)" }
    expectFail("E05_TOO_MANY_KEYWORDS_REJECT") { _ = try buildZenodoMetadata(root: root, entry: e05, repoMeta: reg.repoMeta, allPapers: reg.papers) }
    var e06 = base; e06.palomarId = "PALOMAR-2026-12-04-000029"; e06.palomarUrl = "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1"
    expectFail("E06_PALOMAR_ID_URL_MISMATCH_REJECT") { _ = try buildZenodoMetadata(root: root, entry: e06, repoMeta: reg.repoMeta, allPapers: reg.papers) }
    var badRepo = reg.repoMeta; badRepo.versionDoi = "not-a-doi"
    expectFail("E07_INVALID_REPO_DOI_REJECT") { _ = try buildZenodoMetadata(root: root, entry: base, repoMeta: badRepo, allPapers: reg.papers) }

    // E08: Active PDF /JavaScript
    expectFail("E08_PDF_ACTIVE_JAVASCRIPT_REJECT") { try inspectPdfCleanliness(Array("%PDF-1.5\n1 0 obj<</JavaScript (alert(1))>>endobj\n".utf8), name: "trap.pdf", maxDupKeys: 0) }

    // E09: Forbidden .bbl inside Hexagon ZIP
    let badZip = buildDeterministicStoredZip([
        "main.tex": Array("\\documentclass{article}".utf8),
        "main.bbl": Array("\\begin{thebibliography}".utf8),
    ])
    expectFail("E09_HEXAGON_ZIP_BBL_MEMBER_REJECT") { _ = try validateStoredHexagonZip(badZip) }

    // E10: Token/query/newline redaction
    let red = sanitizeZenodoText("Bearer tok_secret_999 https://zenodo.org/api/deposit?access_token=tok_secret_999\nline2", secretToken: "tok_secret_999")
    record(
        "E10_SECRET_TOKEN_REDACTION",
        !red.contains("tok_secret_999") && !red.contains("access_token=") && !red.contains("\n") && red.contains("Bearer [REDACTED]")
    )

    // E11 & E12: Mid-run TOCTOU file mutation & registry drift
    let tmpDir = FileManager.default.temporaryDirectory.appendingPathComponent("morpheus-zenodo-swift-toctou-\(UUID().uuidString)", isDirectory: true)
    try FileManager.default.createDirectory(at: tmpDir, withIntermediateDirectories: true)
    defer { try? FileManager.default.removeItem(at: tmpDir) }
    let mutReg = tmpDir.appendingPathComponent("paper_dois.json")
    let mutPdf = tmpDir.appendingPathComponent("paper.pdf")
    let origReg = Array("{\"schema_version\":\"1.0.0\"}".utf8)
    let origPdf = Array("%PDF-1.4\n1 0 obj<<>>endobj\n".utf8)
    try Data(origReg).write(to: mutReg)
    try Data(origPdf).write(to: mutPdf)
    let fSealed = try makeSealedFile(filename: "paper.pdf", diskSource: mutPdf, bytes: origPdf)
    let mutPlan = try finalizeSealedPlan(slug: "toctou", paperId: "Test", version: "1.0.0", policy: .pdfOnly, registrySha256: sha256Hex(origReg), metadataJson: "{}", payloadFnv64: 0, files: [fSealed])
    try Data(Array("%PDF-1.4\n1 0 obj<<>>endobj!\n".utf8)).write(to: mutPdf)
    var e11Ok = false
    do { try mutPlan.verifyNoMidrunMutation(registryPath: mutReg) } catch let e as ZenodoError {
        e11Ok = e.message.contains("E_MIDRUN_MUTATION")
    }
    record("E11_MIDRUN_TOCTOU_FILE_MUTATION", e11Ok)
    try Data(origPdf).write(to: mutPdf)
    try Data(Array("{\"schema_version\":\"1.0.0\",\"drifted\":true}".utf8)).write(to: mutReg)
    var e12Ok = false
    do { try mutPlan.verifyNoMidrunMutation(registryPath: mutReg) } catch let e as ZenodoError {
        e12Ok = e.message.contains("E_REGISTRY_DRIFT")
    }
    record("E12_MIDRUN_REGISTRY_DRIFT", e12Ok)

    // E13: Non-idempotent POST retry forbidden + POST 504 fails loud in 1 shot
    var polRej = false
    do { try TransportPolicy(postMaxAttempts: 2, retryIdempotent: true, idempotentMaxAttempts: 3).validate() } catch let e as ZenodoError {
        polRej = e.message.contains("E_POST_RETRY_FORBIDDEN")
    }
    let mockPost504 = MockZenodoTransport(startDepId: 30_000_000)
    mockPost504.injectFault(.post, "/deposit/depositions", .http(code: 504, body: "Gateway Time-out"))
    var fsmPost504 = try TransportFsm(policy: try TransportPolicy.idempotentRetryOnly(3))
    let repPost504 = fsmPost504.runDraft(mockPost504, plan: samplePlan)
    record(
        "E13_POST_SINGLE_SHOT_NO_RETRY",
        polRej && repPost504.postCalls == 1 && repPost504.bytesUploaded == 0 && mockPost504.createdDraftsTotal == 0 && repPost504.finalState == .haltedFailLoud && (repPost504.error?.contains("E_POST_SINGLE_SHOT") ?? false)
    )

    // E14: Upload-before-metadata structurally rejected
    var fsmOrder = try TransportFsm(policy: .strictFailLoud)
    fsmOrder.state = .draftCreated(30_000_001)
    var e14Ok = false
    do { _ = try fsmOrder.guardUploadOrder() } catch let e as ZenodoError {
        e14Ok = e.message.contains("E_UPLOAD_BEFORE_METADATA")
    }
    record("E14_UPLOAD_BEFORE_METADATA_GUARD", e14Ok)

    // E15: Excessive / duplicate / empty files rejected
    let sf1 = try makeSealedFile(filename: "a.pdf", diskSource: nil, bytes: Array("%PDF-1.4\n".utf8))
    let sf2 = try makeSealedFile(filename: "b.tar.gz", diskSource: nil, bytes: Array("tar".utf8))
    let sf3 = try makeSealedFile(filename: "c.zip", diskSource: nil, bytes: Array("zip".utf8))
    let sf4 = try makeSealedFile(filename: "extra.bin", diskSource: nil, bytes: Array("extra".utf8))
    let dup1 = try makeSealedFile(filename: "a.pdf", diskSource: nil, bytes: Array("%PDF-1.4\n".utf8))
    var e15Ok = true
    if (try? finalizeSealedPlan(slug: "s", paperId: "p", version: "1.0.0", policy: .triad, registrySha256: "0", metadataJson: "{}", payloadFnv64: 0, files: [sf1, sf2, sf3, sf4])) != nil { e15Ok = false }
    if (try? finalizeSealedPlan(slug: "s", paperId: "p", version: "1.0.0", policy: .pdfOnly, registrySha256: "0", metadataJson: "{}", payloadFnv64: 0, files: [sf1, sf2])) != nil { e15Ok = false }
    if (try? finalizeSealedPlan(slug: "s", paperId: "p", version: "1.0.0", policy: .triad, registrySha256: "0", metadataJson: "{}", payloadFnv64: 0, files: [sf1, dup1, sf3])) != nil { e15Ok = false }
    if (try? makeSealedFile(filename: "empty.pdf", diskSource: nil, bytes: [])) != nil { e15Ok = false }
    record("E15_EXCESSIVE_DUPLICATE_EMPTY_FILE", e15Ok)

    // E16: Wire MD5 mismatch halts + rolls back
    let mockMd5 = MockZenodoTransport(startDepId: 30_000_010)
    mockMd5.corruptMd5ForFile = samplePlan.files[0].filename
    var fsmMd5 = try TransportFsm(policy: .strictFailLoud)
    let repMd5 = fsmMd5.runDraft(mockMd5, plan: samplePlan)
    record(
        "E16_WIRE_MD5_MISMATCH_ROLLBACK",
        repMd5.deleteCalls == 1 && mockMd5.activeDrafts.isEmpty && repMd5.finalState == .rolledBack(30_000_010) && (repMd5.error?.contains("E_WIRE_MD5_MISMATCH") ?? false)
    )

    // E17: Metadata HTTP 400 fails BEFORE uploading files + rolls back
    let mock400 = MockZenodoTransport(startDepId: 30_000_020)
    mock400.injectFault(.put, "/deposit/depositions/", .http(code: 400, body: "Validation error"))
    var fsm400 = try TransportFsm(policy: .strictFailLoud)
    let rep400 = fsm400.runDraft(mock400, plan: samplePlan)
    record(
        "E17_METADATA_400_ZERO_BYTES_ROLLBACK",
        rep400.putFileCalls == 0 && rep400.bytesUploaded == 0 && rep400.deleteCalls == 1 && mock400.activeDrafts.isEmpty && rep400.finalState == .rolledBack(30_000_020)
    )

    // E18: Idempotent PUT 504: strict fail-loud rolls back; opt-in retry recovers with warning & 0 duplicate drafts
    let mockStrict = MockZenodoTransport(startDepId: 30_000_030)
    mockStrict.injectFault(.put, "/files/bucket-", .http(code: 504, body: "Gateway Time-out"))
    var fsmStrict = try TransportFsm(policy: .strictFailLoud)
    let repStrict = fsmStrict.runDraft(mockStrict, plan: samplePlan)

    let mockRetry = MockZenodoTransport(startDepId: 30_000_040)
    mockRetry.injectFault(.put, "/files/bucket-", .http(code: 504, body: "Gateway Time-out"))
    var fsmRetry = try TransportFsm(policy: try TransportPolicy.idempotentRetryOnly(3))
    let repRetry = fsmRetry.runDraft(mockRetry, plan: samplePlan)

    record(
        "E18_PUT_504_STRICT_VS_IDEMPOTENT_RETRY",
        repStrict.finalState == .rolledBack(30_000_030) && mockStrict.activeDrafts.isEmpty && repStrict.retryWarnings.isEmpty
            && repRetry.finalState == .completeDraft(30_000_040, "10.5281/zenodo.30000040")
            && repRetry.postCalls == 1 && repRetry.retryWarnings.count == 1
            && mockRetry.createdDraftsTotal == 1 && mockRetry.activeDrafts.count == 1
    )

    return (caught, acc)
}

func runFleetVerdict(root: URL) throws {
    guard sha256Hex(Array("abc".utf8)) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
          sha256Hex([]) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
          wireMd5Hex(Array("abc".utf8)) == "900150983cd24fb0d6963f7d28e17f72",
          wireMd5Hex([]) == "d41d8cd98f00b204e9800998ecf8427e" else {
        throw ZenodoError("Crypto vector self-check failed")
    }
    let regUrl = root.appendingPathComponent("data/zenodo/paper_dois.json")
    let reg = try loadRegistry(at: regUrl)
    guard reg.papers.count >= 19 else { throw ZenodoError("Expected >= 19 canonical papers") }
    let lastIdx = reg.papers.count - 1
    for (idx, entry) in reg.papers.enumerated() {
        let p1 = try buildZenodoMetadata(root: root, entry: entry, repoMeta: reg.repoMeta, allPapers: reg.papers).toCanonicalJson()
        if idx == 0 || idx == lastIdx {
            let p2 = try buildZenodoMetadata(root: root, entry: entry, repoMeta: reg.repoMeta, allPapers: reg.papers).toCanonicalJson()
            if p1 != p2 { throw ZenodoError("Z6 FAIL: nondeterministic metadata JSON on \(entry.slug)") }
        }
    }
    let samplePlan = try sealUploadPlan(root: root, reg: reg, entry: reg.papers[0], policy: .pdfOnly)
    try samplePlan.verifyNoMidrunMutation(registryPath: regUrl)
    if samplePlan.files.count != 1 { throw ZenodoError("Z4 FAIL: pdf-only expected 1 file") }
    let (traps, trapXor) = try run18EdgeTrapsDetailed(root: root, reg: reg, samplePlan: samplePlan)
    guard traps == 18 else { throw ZenodoError("Edge traps failed: \(traps)/18") }
    print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"zenodo_publisher_swift\",\"language\":\"Pure Swift 6.4\",\"status\":\"PASS\",\"traps_passed\":\(traps),\"traps_total\":18,\"digest\":\"xor=\(hex16(trapXor))\"}")
}

func runSelfTest(root: URL, jsonMode: Bool) throws {
    let t0 = Date()
    guard sha256Hex(Array("abc".utf8)) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
          wireMd5Hex(Array("abc".utf8)) == "900150983cd24fb0d6963f7d28e17f72" else {
        throw ZenodoError("Crypto vector self-check failed")
    }
    let regUrl = root.appendingPathComponent("data/zenodo/paper_dois.json")
    let reg = try loadRegistry(at: regUrl)
    guard reg.papers.count >= 19 else { throw ZenodoError("Expected >= 19 canonical papers") }

    var payloadXor: UInt64 = 0
    var pdfShaXor: UInt64 = 0
    var pdfMd5Xor: UInt64 = 0
    var tarShaXor: UInt64 = 0
    var tarMd5Xor: UInt64 = 0
    var planXor: UInt64 = 0
    var totalTriad = 0
    var totalPdfOnly = 0
    var firstPlan: SealedUploadPlan? = nil

    for entry in reg.papers {
        let p1 = try buildZenodoMetadata(root: root, entry: entry, repoMeta: reg.repoMeta, allPapers: reg.papers).toCanonicalJson()
        let p2 = try buildZenodoMetadata(root: root, entry: entry, repoMeta: reg.repoMeta, allPapers: reg.papers).toCanonicalJson()
        if p1 != p2 { throw ZenodoError("Z6 FAIL: nondeterministic metadata JSON on \(entry.slug)") }
        let planTriad = try sealUploadPlan(root: root, reg: reg, entry: entry, policy: .triad)
        try planTriad.verifyNoMidrunMutation(registryPath: regUrl)
        payloadXor ^= planTriad.payloadFnv64
        pdfShaXor ^= fnv1a64String(planTriad.files[0].sha256)
        pdfMd5Xor ^= fnv1a64String(planTriad.files[0].md5)
        tarShaXor ^= fnv1a64String(planTriad.files[1].sha256)
        tarMd5Xor ^= fnv1a64String(planTriad.files[1].md5)
        planXor ^= fnv1a64String(planTriad.planSha256)
        totalTriad += planTriad.totalBytes

        let planPdf = try sealUploadPlan(root: root, reg: reg, entry: entry, policy: .pdfOnly)
        if planPdf.files.count != 1 { throw ZenodoError("Z4 FAIL: pdf-only expected 1 file") }
        totalPdfOnly += planPdf.totalBytes
        if firstPlan == nil { firstPlan = planTriad }
    }

    guard let sample = firstPlan else { throw ZenodoError("No sample plan") }
    let traps = try run18EdgeTraps(root: root, reg: reg, samplePlan: sample)
    guard traps == 18 else { throw ZenodoError("Edge traps failed: \(traps)/18") }
    let elapsedMs = Date().timeIntervalSince(t0) * 1000.0

    if jsonMode {
        print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"zenodo_publisher_swift\",\"status\":\"PASS\",\"papers\":\(reg.papers.count),\"traps_passed\":\(traps),\"traps_total\":18,\"payload_xor\":\"\(hex16(payloadXor))\",\"pdf_sha_xor\":\"\(hex16(pdfShaXor))\",\"pdf_md5_xor\":\"\(hex16(pdfMd5Xor))\",\"tar_sha_xor\":\"\(hex16(tarShaXor))\",\"tar_md5_xor\":\"\(hex16(tarMd5Xor))\",\"plan_xor\":\"\(hex16(planXor))\",\"elapsed_ms\":\(String(format: "%.2f", elapsedMs))}")
    } else {
        print("[PASS] Zenodo Per-Paper Publisher (Pure Swift 6.4): \(reg.papers.count)/\(reg.papers.count) papers sealed (triad=\(totalTriad) B, pdf-only=\(totalPdfOnly) B), isSupplementedBy->\(reg.repoMeta.versionDoi), \(traps)/18 edge-case traps caught (E01-E18), payload_xor=\(hex16(payloadXor)), pdf_sha_xor=\(hex16(pdfShaXor)), pdf_md5_xor=\(hex16(pdfMd5Xor)), tar_sha_xor=\(hex16(tarShaXor)), tar_md5_xor=\(hex16(tarMd5Xor)) (\(String(format: "%.2f", elapsedMs)) ms)")
    }
}

func runBenchmark(root: URL, iters: Int, policy: BundlePolicy) throws {
    let regUrl = root.appendingPathComponent("data/zenodo/paper_dois.json")
    let t0 = Date()
    var lastPx: UInt64 = 0
    var lastPmd5: UInt64 = 0
    var lastTmd5: UInt64 = 0
    var papersPerIter = 0
    var bytesPerIter = 0

    for _ in 0..<iters {
        let reg = try loadRegistry(at: regUrl)
        papersPerIter = reg.papers.count
        var px: UInt64 = 0, pmd5: UInt64 = 0, tmd5: UInt64 = 0, btot = 0
        for entry in reg.papers {
            let plan = try sealUploadPlan(root: root, reg: reg, entry: entry, policy: policy)
            try plan.verifyNoMidrunMutation(registryPath: regUrl)
            px ^= plan.payloadFnv64
            pmd5 ^= fnv1a64String(plan.files[0].md5)
            if plan.files.count >= 2 { tmd5 ^= fnv1a64String(plan.files[1].md5) }
            btot += plan.totalBytes
        }
        lastPx = px; lastPmd5 = pmd5; lastTmd5 = tmd5; bytesPerIter = btot
    }

    let totalS = Date().timeIntervalSince(t0)
    let totalMs = totalS * 1000.0
    let msPerIter = totalMs / Double(iters)
    let usPerPaper = (msPerIter * 1000.0) / Double(max(1, papersPerIter))
    let totalMb = (Double(bytesPerIter) * Double(iters)) / (1024.0 * 1024.0)
    let throughput = totalS > 0 ? totalMb / totalS : 0.0
    print("[BENCH:swift] policy=\(policy.rawValue) iters=\(iters) papers=\(papersPerIter) total_ms=\(String(format: "%.2f", totalMs)) ms_per_iter=\(String(format: "%.2f", msPerIter)) us_per_paper=\(String(format: "%.1f", usPerPaper)) bytes_per_iter=\(bytesPerIter) throughput_mbs=\(String(format: "%.2f", throughput)) payload_xor=\(hex16(lastPx)) pdf_md5_xor=\(hex16(lastPmd5)) tar_md5_xor=\(hex16(lastTmd5))")
}

// MARK: - Main Entrypoint

do {
    let args = Array(CommandLine.arguments.dropFirst())
    var selfTest = false
    var verdictJson = false
    var jsonMode = false
    var benchIters: Int? = nil
    var paperSlug: String? = nil
    var policy: BundlePolicy = .triad

    var idx = 0
    while idx < args.count {
        switch args[idx] {
        case "--self-test": selfTest = true
        case "--verdict-json": verdictJson = true
        case "--json": jsonMode = true
        case "--bench":
            idx += 1
            guard idx < args.count, let n = Int(args[idx]), n > 0 else { throw ZenodoError("Invalid --bench value") }
            benchIters = n
        case "--paper":
            idx += 1
            guard idx < args.count else { throw ZenodoError("--paper requires slug") }
            paperSlug = args[idx]
        case "--bundle-policy":
            idx += 1
            guard idx < args.count, let pol = BundlePolicy(rawValue: args[idx]) else {
                throw ZenodoError("Unknown --bundle-policy (expected triad|pdf-only)")
            }
            policy = pol
        default:
            throw ZenodoError("Unknown flag: \(args[idx])")
        }
        idx += 1
    }
    if !selfTest && !verdictJson && benchIters == nil && paperSlug == nil { selfTest = true }

    let root = try findRepoRoot()
    if verdictJson {
        try runFleetVerdict(root: root)
        exit(0)
    }
    if selfTest {
        try runSelfTest(root: root, jsonMode: jsonMode)
    }
    if let slug = paperSlug {
        let regUrl = root.appendingPathComponent("data/zenodo/paper_dois.json")
        let reg = try loadRegistry(at: regUrl)
        let selected = (slug == "all") ? reg.papers : reg.papers.filter { $0.slug == slug }
        if selected.isEmpty { throw ZenodoError("Unknown paper slug: \(slug)") }
        for entry in selected {
            let plan = try sealUploadPlan(root: root, reg: reg, entry: entry, policy: policy)
            try plan.verifyNoMidrunMutation(registryPath: regUrl)
            print("[SEALED:swift] \(plan.paperId) (\(plan.slug)) v\(plan.version) | policy=\(plan.policy.rawValue) | files=\(plan.files.count) (\(plan.totalBytes) B) | payload_fnv=\(hex16(plan.payloadFnv64)) | plan_sha256=\(plan.planSha256.prefix(16))")
            for f in plan.files {
                print("  - \(f.filename) (\(f.size) B, sha256=\(f.sha256.prefix(12)), md5=\(f.md5.prefix(12)))")
            }
        }
    }
    if let iters = benchIters {
        try runBenchmark(root: root, iters: iters, policy: policy)
    }
} catch let e as ZenodoError {
    print("[FAIL] Zenodo Per-Paper Publisher (Pure Swift 6.4): \(e.message)")
    exit(1)
} catch {
    print("[FAIL] Zenodo Per-Paper Publisher (Pure Swift 6.4): \(error)")
    exit(1)
}
