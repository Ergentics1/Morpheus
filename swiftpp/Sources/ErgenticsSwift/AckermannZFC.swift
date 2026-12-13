// SPDX-License-Identifier: MIT
import Foundation

/// Lane 2 (Pure Swift 6.4, zero C++ imports) independent Ackermann `ZFC - Inf`
/// model verifier for the ERGENTICS.md 3-lane Swift++ Triple-Check method.
public struct AckermannDigestSwift: Sendable, Equatable {
    public let seamXor: UInt64
    public let seamFnv: UInt64
    public let checksPassed: UInt64
    public let allOk: Bool

    public init(seamXor: UInt64, seamFnv: UInt64, checksPassed: UInt64, allOk: Bool) {
        self.seamXor = seamXor
        self.seamFnv = seamFnv
        self.checksPassed = checksPassed
        self.allOk = allOk
    }
}

@inline(__always)
public func ackermannMemSwift(_ i: UInt64, _ n: UInt64) -> Bool {
    i < 64 && (((n >> i) & 1) == 1)
}

@inline(__always)
public func ackermannPairSwift(_ a: UInt64, _ b: UInt64) -> UInt64 {
    if a >= 64 || b >= 64 { return 0 }
    return (UInt64(1) << a) | (UInt64(1) << b)
}

public func ackermannUnionSwift(_ a: UInt64) -> UInt64 {
    var u: UInt64 = 0
    for y in UInt64(0)..<64 {
        if ackermannMemSwift(y, a) {
            u |= y
        }
    }
    return u
}

public func ackermannSepEvenSwift(_ a: UInt64) -> UInt64 {
    var b: UInt64 = 0
    for x in UInt64(0)..<64 {
        if ackermannMemSwift(x, a) && (x % 2 == 0) {
            b |= (UInt64(1) << x)
        }
    }
    return b
}

public func ackermannFoundationMinSwift(_ n: UInt64) -> UInt64 {
    for y in UInt64(0)..<64 {
        if ackermannMemSwift(y, n) { return y }
    }
    return 64
}

@inline(__always)
private func ackermannSplitMix64Swift(_ x: UInt64) -> UInt64 {
    var z = x &+ 0x9E3779B97F4A7C15
    z = (z ^ (z >> 30)) &* 0xBF58476D1CE4E5B9
    z = (z ^ (z >> 27)) &* 0x94D049BB133111EB
    return z ^ (z >> 31)
}

@inline(__always)
private func ackermannFnvStepSwift(_ h: UInt64, _ v: UInt64) -> UInt64 {
    var acc = h
    for i in 0..<8 {
        acc ^= (v >> UInt64(i * 8)) & 0xFF
        acc = acc &* 0x100000001B3
    }
    return acc
}

/// Independent Lane 2 (Pure Swift 6.4) Ackermann ZFC - Inf sweep.
public func ackermannZfcSweepSwift() -> AckermannDigestSwift {
    var state: UInt64 = 0x41434B45524D414E // "ACKERMAN"
    var xorAcc: UInt64 = 0
    var fnv: UInt64 = 0xCBF29CE484222325
    var passed: UInt64 = 0
    var ok = true

    for a in UInt64(0)..<32 {
        let u = ackermannUnionSwift(a)
        let sep = ackermannSepEvenSwift(a)
        if a > 0 {
            let y = ackermannFoundationMinSwift(a)
            if !ackermannMemSwift(y, a) || (y & a) != 0 { ok = false }
        }
        let b = (a &* 7 &+ 3) % 32
        let p = ackermannPairSwift(a, b)
        if !ackermannMemSwift(a, p) || !ackermannMemSwift(b, p) { ok = false }
        if (sep & ~a) != 0 { ok = false }

        let record = u ^ (sep << 16) ^ (p << 32) ^ a
        state = ackermannSplitMix64Swift(state ^ record)
        xorAcc ^= state
        fnv = ackermannFnvStepSwift(fnv, record)
        passed += 1
    }
    return AckermannDigestSwift(seamXor: xorAcc, seamFnv: fnv, checksPassed: passed, allOk: ok)
}
