// Morpheus End-to-End Correspondence Principle Pure Swift 6.4 Oracle (MIT License)
//
// Zero external dependencies (Swift standard library + Glibc/Darwin math only).
// Independently recomputes all 8 correspondence kernels (K1-K8) from first
// principles across multi-point dimensionless regime sweeps & out-of-regime
// negative controls, producing bit-exact SplitMix64 + FNV-1a64 seam parity
// with Pure Python, Zero-Crate Pure Rust, and Dual-Compiler Hardware-FENV C++20.

#if canImport(Glibc)
import Glibc
#elseif canImport(Darwin)
import Darwin
#endif

let SEED_CORR: UInt64 = 0x4D4F_5250_4843_4F52 // "MORPHCOR"
let EULER_GAMMA: Double = 0.577215664901532860606512090082402431
let PI: Double = Double.pi

@inline(__always)
func splitmix64Step(_ state: inout UInt64) -> UInt64 {
    state = state &+ 0x9E37_79B9_7F4A_7C15
    var z = state
    z = (z ^ (z >> 30)) &* 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) &* 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

func fnv1a64(_ records: [UInt64]) -> UInt64 {
    var h: UInt64 = 0xCBF2_9CE4_8422_2325
    for v in records {
        for b in 0..<8 {
            h ^= (v >> (8 * b)) & 0xFF
            h = h &* 0x0100_0000_01B3
        }
    }
    return h
}

func xorFold(_ records: [UInt64]) -> UInt64 {
    records.reduce(0) { $0 ^ $1 }
}

func evaluateEnvelope(_ deeper: Double, _ older: Double, _ regimeEps: Double, _ bound: Double) -> (Bool, Double) {
    guard deeper.isFinite && older.isFinite && regimeEps.isFinite && bound.isFinite && bound >= 0.0 else {
        return (false, Double.nan)
    }
    let err = abs(deeper - older)
    return (err <= bound, err)
}

func mobius(_ n: Int64) -> Int64 {
    var x = n
    var mu: Int64 = 1
    var p: Int64 = 2
    while p * p <= x {
        if x % p == 0 {
            x /= p
            if x % p == 0 { return 0 }
            mu = -mu
        }
        p += 1
    }
    if x > 1 { mu = -mu }
    return mu
}

func runK1() -> [UInt64]? {
    let spec: [(Int64, Int64)] = [(3, 1), (-3, 1), (2, 6), (-2, 6), (1, 3), (-1, 3), (0, 4)]
    func psum(_ lam: Int64, _ m: Int) -> Int64 {
        if m == 0 { return 2 }
        if m == 1 { return lam }
        var a: Int64 = 2
        var b: Int64 = lam
        for _ in 2...m {
            let c = lam * b - 2 * a
            a = b
            b = c
        }
        return b
    }
    func nNauru(_ m: Int) -> Int64 {
        var tot: Int64 = 0
        for (lam, mult) in spec { tot += mult * psum(lam, m) }
        if m % 2 == 0 { tot += 24 }
        return tot
    }
    func piNauru(_ m: Int) -> Int64? {
        var s: Int64 = 0
        for d in 1...m where m % d == 0 {
            s += mobius(Int64(m / d)) * nNauru(d)
        }
        guard s % Int64(m) == 0 else { return nil }
        return s / Int64(m)
    }

    var recs: [UInt64] = []
    for m in stride(from: 6, through: 24, by: 2) {
        let nw = nNauru(m)
        guard let pi = piNauru(m) else { return nil }
        let mainTerm: Int64 = 1 << (m + 1)
        let sqrtPow: Int64 = 1 << (m / 2)
        guard abs(nw - mainTerm) <= 44 * sqrtPow + 26 else { return nil }
        guard abs(Int64(m) * pi - mainTerm) <= 48 * sqrtPow else { return nil }
        let eps = pow(2.0, -Double(m) / 2.0)
        guard evaluateEnvelope(Double(nw) / Double(mainTerm), 1.0, eps, 22.0 * eps + 13.0 * eps * eps).0 else { return nil }
        guard evaluateEnvelope(Double(Int64(m) * pi) / Double(mainTerm), 1.0, eps, 24.0 * eps).0 else { return nil }
        let rec: UInt64 = (1 << 56) ^ (UInt64(m) << 48) ^ UInt64(bitPattern: nw) ^ (UInt64(bitPattern: pi) << 17)
        recs.append(rec)
    }

    let lam53 = 2.8565
    let disc53 = lam53 * lam53 - 8.0
    guard disc53 > 0.0 else { return nil }
    let u53 = 0.5 * (lam53 + sqrt(disc53))
    guard pow(u53 / sqrt(2.0), 24.0) > 25.0 else { return nil }
    return recs
}

func runK2() -> [UInt64]? {
    var prevErr: Double? = nil
    for k in 0..<7 {
        let phi = 2.0 / Double(1 << k)
        let lamDeep = sqrt(5.0 + 4.0 * cos(phi / 4.0))
        let lamOld = 3.0 - (phi * phi) / 48.0
        let bnd = (phi * phi * phi * phi) / 24576.0
        let (ok, err) = evaluateEnvelope(lamDeep, lamOld, phi, bnd)
        guard ok && lamDeep >= lamOld - 1e-15 else { return nil }
        if let pe = prevErr { guard err < pe / 15.0 else { return nil } }
        prevErr = err
    }

    let phiOob = 4.0 * PI
    let oobErr = abs(sqrt(5.0 + 4.0 * cos(phiOob / 4.0)) - (3.0 - phiOob * phiOob / 48.0))
    let phiC = 4.0 * acos(0.75)
    guard oobErr > 1.28 && sqrt(5.0 + 4.0 * cos((phiC - 0.1) / 4.0)) > 2.0 * sqrt(2.0) else { return nil }

    var state = SEED_CORR ^ 0x2002
    var recs: [UInt64] = []
    for i in UInt64(0)..<64 {
        let r = splitmix64Step(&state)
        let b = Int64(8 + (r % 32))
        let a = Int64(1 + ((r >> 16) % UInt64(b)))
        let a2 = a * a, a4 = a2 * a2, a6 = a4 * a2
        let b2 = b * b, b4 = b2 * b2, b6 = b4 * b2, b8 = b4 * b4
        let lhs = 20 * (9 * b2 - a2) * (9 * b2 - a2) * b2
        let rhs = 1620 * b6 - 360 * a2 * b4 + 30 * a4 * b2 - a6
        let loMargin = rhs - lhs
        let cosUpper = 82944 * b8 - 18432 * a2 * b6 + 1536 * a4 * b4
        let envRoot = 288 * b4 - 32 * a2 * b2 + a4
        let hiMargin = envRoot * envRoot - cosUpper
        guard loMargin >= 0 && hiMargin >= 0 else { return nil }
        let phi = 4.0 * Double(a) / Double(b)
        guard evaluateEnvelope(sqrt(5.0 + 4.0 * cos(phi / 4.0)), 3.0 - (phi * phi) / 48.0, phi, pow(phi, 4.0) / 24576.0).0 else { return nil }
        recs.append((2 << 56) ^ (i << 48) ^ UInt64(bitPattern: loMargin) ^ UInt64(bitPattern: hiMargin))
    }
    return recs
}

func runK3() -> [UInt64]? {
    var succ = Array(repeating: (0, 0), count: 72)
    var step = Array(repeating: 0, count: 72)
    for v in 0..<24 {
        let r = v % 12
        for mv in 0..<3 {
            let e = 3 * v + mv
            let u: Int
            let s: Int
            if v < 12 {
                if mv == 0 { u = 12 + r; s = -1 }
                else if mv == 1 { u = 12 + (r + 4) % 12; s = -1 }
                else { u = 12 + (r + 9) % 12; s = 2 }
            } else {
                if mv == 0 { u = r; s = 1 }
                else if mv == 1 { u = (r + 8) % 12; s = 1 }
                else { u = (r + 3) % 12; s = -2 }
            }
            step[e] = s
            var pair: [Int] = []
            for mv2 in 0..<3 where mv2 != mv { pair.append(3 * u + mv2) }
            succ[e] = (pair[0], pair[1])
        }
    }

    let MMAX = 40
    let WMAX = 8
    let OFF = 2 * MMAX
    let STRIDE = 4 * MMAX + 1
    var nDw = Array(repeating: Array(repeating: Int64(0), count: 2 * WMAX + 1), count: MMAX + 1)
    var nTot = Array(repeating: Int64(0), count: MMAX + 1)
    var cur = Array(repeating: Int64(0), count: 72 * STRIDE)
    var nxt = Array(repeating: Int64(0), count: 72 * STRIDE)

    for e0 in [0, 1, 2, 36, 37, 38] {
        for idx in 0..<cur.count { cur[idx] = 0 }
        cur[e0 * STRIDE + OFF] = 1
        for d in 1...MMAX {
            for idx in 0..<nxt.count { nxt[idx] = 0 }
            let lo = OFF - 2 * (d - 1)
            let hi = OFF + 2 * (d - 1)
            for e in 0..<72 {
                let s = step[e]
                let (e1, e2) = succ[e]
                let base = e * STRIDE
                let base1 = e1 * STRIDE
                let base2 = e2 * STRIDE
                for pos in lo...hi {
                    let cnt = cur[base + pos]
                    if cnt == 0 { continue }
                    let np = pos + s
                    nxt[base1 + np] += cnt
                    nxt[base2 + np] += cnt
                }
            }
            swap(&cur, &nxt)
            if d % 2 == 0 {
                let base0 = e0 * STRIDE
                for pos in 0..<STRIDE {
                    let cnt = cur[base0 + pos]
                    if cnt == 0 { continue }
                    let sw = pos - OFF
                    guard sw % 12 == 0 else { return nil }
                    let w = sw / 12
                    if w >= -WMAX && w <= WMAX {
                        nDw[d][w + WMAX] += 12 * cnt
                    }
                    nTot[d] += 12 * cnt
                }
            }
        }
    }

    func h4(_ z: Double) -> Double { let z2 = z * z; return z2 * z2 - 6.0 * z2 + 3.0 }
    func h6(_ z: Double) -> Double { let z2 = z * z, z4 = z2 * z2; return z4 * z2 - 15.0 * z4 + 45.0 * z2 - 15.0 }
    func h8(_ z: Double) -> Double {
        let z2 = z * z, z4 = z2 * z2, z6 = z4 * z2
        return z4 * z4 - 28.0 * z6 + 210.0 * z4 - 420.0 * z2 + 105.0
    }

    var recs: [UInt64] = []
    var tv2_40 = 0.0
    var tv6_40 = 0.0
    for m in [16, 20, 24, 28, 32, 36, 40] {
        var piW = Array(repeating: Int64(0), count: 2 * WMAX + 1)
        var sumPi: Int64 = 0
        for wi in 0..<(2 * WMAX + 1) {
            let w = wi - WMAX
            var val: Int64 = 0
            for d in 1...m where m % d == 0 {
                let k = m / d
                if w % k == 0 {
                    let wsSub = w / k
                    if wsSub >= -WMAX && wsSub <= WMAX {
                        val += mobius(Int64(k)) * nDw[d][wsSub + WMAX]
                    }
                }
            }
            guard val % Int64(m) == 0 else { return nil }
            piW[wi] = val / Int64(m)
            sumPi += piW[wi]
        }
        var totVal: Int64 = 0
        for d in 1...m where m % d == 0 { totVal += mobius(Int64(m / d)) * nTot[d] }
        let piTot = totVal / Int64(m)
        guard sumPi == piTot else { return nil }

        var probs = Array(repeating: 0.0, count: 2 * WMAX + 1)
        var variance = 0.0
        var m4 = 0.0
        for wi in 0..<(2 * WMAX + 1) {
            let p = Double(piW[wi]) / Double(piTot)
            let w = Double(wi - WMAX)
            probs[wi] = p
            variance += p * w * w
            m4 += p * w * w * w * w
        }
        let kex = m4 / (variance * variance) - 3.0
        let mf = Double(m)
        guard evaluateEnvelope(mf * kex, -8.5, 1.0 / mf, 14.0 * mf * mf * pow(2.0, -mf / 2.0)).0 else { return nil }

        let sig2 = mf / 24.0
        let sig = sqrt(sig2)
        func calcTV(_ order: Int) -> Double {
            var raw = Array(repeating: 0.0, count: 2 * WMAX + 1)
            var zsum = 0.0
            for wi in 0..<(2 * WMAX + 1) {
                let w = Double(wi - WMAX)
                let g = exp(-0.5 * w * w / sig2)
                let z = w / sig
                var v = g
                if order == 4 {
                    v = g * (1.0 - (17.0 / (48.0 * mf)) * h4(z))
                } else if order == 6 {
                    v = g * (1.0 - (17.0 / (48.0 * mf)) * h4(z) +
                             (1469.0 / (2880.0 * mf * mf)) * h6(z) +
                             (289.0 / (4608.0 * mf * mf)) * h8(z))
                }
                if v < 0.0 { v = 0.0 }
                raw[wi] = v
                zsum += v
            }
            var s = 0.0
            for wi in 0..<(2 * WMAX + 1) { s += abs(probs[wi] - raw[wi] / zsum) }
            return 0.5 * s
        }
        let tv2 = calcTV(2), tv4 = calcTV(4), tv6 = calcTV(6)
        guard tv6 < tv4 && tv4 < tv2 else { return nil }
        guard tv2 <= 0.75 / mf && tv4 <= 4.2 / (mf * mf) && tv6 <= 60.0 / (mf * mf * mf) else { return nil }
        if m == 40 { tv2_40 = tv2; tv6_40 = tv6 }

        let rec: UInt64 = (3 << 56) ^ (UInt64(m) << 48) ^ UInt64(bitPattern: piTot) ^
                          (UInt64(bitPattern: piW[WMAX]) << 9) ^ (UInt64(bitPattern: piW[WMAX + 1]) << 19)
        recs.append(rec)
    }
    guard tv2_40 > 4.2 / 1600.0 && tv2_40 / tv6_40 > 70.0 else { return nil }
    return recs
}

func runK4() -> [UInt64]? {
    var prevErr: Double? = nil
    for k in 1...5 {
        let q = 1.0 / Double(1 << k)
        let (ok, err) = evaluateEnvelope((q * q) / (1.0 - q * q), q * q, q, (4.0 / 3.0) * pow(q, 4.0))
        guard ok else { return nil }
        if let pe = prevErr { guard err < pe / 15.0 else { return nil } }
        prevErr = err
    }

    var state = SEED_CORR ^ 0x4004
    var recs: [UInt64] = []
    for i in UInt64(0)..<64 {
        let r = splitmix64Step(&state)
        let b = Int64(16 + (r % 48))
        let a = Int64(1 + ((r >> 16) % UInt64(b / 2)))
        let a2 = a * a, b2 = b * b, a4 = a2 * a2
        let margin = 4 * a4 * (b2 - a2) - 3 * a4 * b2
        guard margin >= 0 else { return nil }
        let q = Double(a) / Double(b)
        guard evaluateEnvelope((q * q) / (1.0 - q * q), q * q, q, (4.0 / 3.0) * pow(q, 4.0)).0 else { return nil }
        recs.append((4 << 56) ^ (i << 48) ^ UInt64(bitPattern: margin))
    }

    let aOob: Int64 = 19, bOob: Int64 = 20
    let a4Oob = (aOob * aOob) * (aOob * aOob)
    let oobExcess = 3 * a4Oob * (bOob * bOob) - 4 * a4Oob * (bOob * bOob - aOob * aOob)
    let qOob = 0.95
    guard oobExcess == 136_055_124 && !evaluateEnvelope((qOob * qOob) / (1.0 - qOob * qOob), qOob * qOob, qOob, (4.0 / 3.0) * pow(qOob, 4.0)).0 else {
        return nil
    }
    recs.append((4 << 56) ^ (0xFF << 48) ^ UInt64(bitPattern: oobExcess))
    return recs
}

func runK5() -> [UInt64]? {
    let limitVal = -0.5 * PI
    for s in [1e2, 1e4, 1e8, 1e16, 1e33, 1e77, 1e150, 1e300] {
        let dCf = limitVal + 0.5 / s
        guard dCf.isFinite else { return nil }
        guard evaluateEnvelope(dCf, limitVal, 1.0 / s, 0.5 / s + 1e-15).0 else { return nil }
    }

    let sBad = 1e17
    let th = 2.0 / sBad
    let pi2_6 = (PI * PI) / 6.0
    let reLi2Naive = pi2_6 - 0.25 * th * (2.0 * PI - th)
    let deltaNaive = 0.5 * sBad * (reLi2Naive - pi2_6)
    let naiveRelErr = abs(deltaNaive - (limitVal + 0.5 / sBad)) / abs(limitVal)
    guard naiveRelErr > 0.99 else { return nil }

    let dispH = 1.0 / sqrt(257.0 / 90.0)
    let dispB = 1.0 / sqrt(437.0 / 90.0)
    guard abs(dispH - 0.5917723823643537) < 1e-12 && dispB < dispH else { return nil }

    var state = SEED_CORR ^ 0x5005
    var recs: [UInt64] = []
    for i in UInt64(0)..<64 {
        let r = splitmix64Step(&state)
        let pd = Int64(7 + (r % 57))
        let pn = Int64(20 + ((r >> 12) % 181))
        let s = Int64(10 + ((r >> 24) % 491))
        let naiveScaled = s * (2 * s * (pn * pn) - 6 * (2 * pn * pd * s - 2 * pd * pd) - 2 * s * (pn * pn))
        let exactNum = 12 * s * (-pn * pd * s + pd * pd)
        guard naiveScaled == exactNum else { return nil }
        recs.append((5 << 56) ^ (i << 48) ^ UInt64(exactNum.magnitude))
    }
    return recs
}

func runK6() -> [UInt64]? {
    var prevDt: Double? = nil
    var hSum = 0.0
    var curN = 0
    for n in [10, 25, 50, 100, 250, 500, 1000, 5000, 10000] {
        var blk = 0.0
        for k in stride(from: n, through: curN + 1, by: -1) { blk += 1.0 / Double(k) }
        hSum += blk
        curN = n
        let nf = Double(n)
        let gCl = hSum - log(nf)
        let gDt = hSum - log(nf + 0.5)
        let errCl = gCl - EULER_GAMMA
        let errDt = gDt - EULER_GAMMA
        guard 1.0 / (2.0 * (nf + 1.0)) < errCl && errCl < 1.0 / (2.0 * nf) else { return nil }
        guard 1.0 / (24.0 * (nf + 1.0) * (nf + 1.0)) < errDt && errDt < 1.0 / (24.0 * nf * nf) else { return nil }
        guard evaluateEnvelope(gCl - gDt, 1.0 / (2.0 * nf), 1.0 / nf, 1.0 / (8.0 * nf * nf)).0 else { return nil }
        if let pdt = prevDt { guard errDt < pdt else { return nil } }
        prevDt = errDt
    }

    var h10 = 0.0
    for k in stride(from: 10, through: 1, by: -1) { h10 += 1.0 / Double(k) }
    guard (h10 - log(10.0)) - EULER_GAMMA > 115.0 / 2400.0 else { return nil }

    var state = SEED_CORR ^ 0x6006
    var recs: [UInt64] = []
    for i in UInt64(0)..<64 {
        let r = splitmix64Step(&state)
        let n = Int64(10 + (r % 1991))
        let speedupMargin = 24 * n * n - 2 * (n + 1)
        let padeMargin = 2 * n * (4 * n + 1) - 8 * n * n
        guard speedupMargin > 0 && padeMargin == 2 * n else { return nil }
        let nf = Double(n)
        let diff = 0.5 / nf - log(1.0 + 0.5 / nf)
        guard diff > 0.0 && diff <= 1.0 / (8.0 * nf * nf) else { return nil }
        recs.append((6 << 56) ^ (i << 48) ^ UInt64(bitPattern: speedupMargin) ^ UInt64(bitPattern: padeMargin))
    }
    return recs
}

func runK7() -> [UInt64]? {
    var prevDiff: Double? = nil
    for p in [Int64(2), 3, 5, 7, 11, 17, 37, 101, 503, 1999] {
        let u = Double(p * p)
        let alg = 1.0 + 1.0 / (3.0 * (u - 1.0))
        let taylor = 1.0 + 1.0 / (3.0 * u)
        let exactCbrt = cbrt(u / (u - 1.0))
        let eps = 1.0 / u
        guard alg > exactCbrt else { return nil }
        let (okT, diffT) = evaluateEnvelope(alg, taylor, eps, (4.0 / 9.0) * eps * eps + 1e-15)
        let (okC, _) = evaluateEnvelope(alg * alg * alg, u / (u - 1.0), eps, (2.0 / 3.0) * eps * eps + 1e-15)
        guard okT && okC else { return nil }
        if let pd = prevDiff { guard diffT < pd else { return nil } }
        prevDiff = diffT
    }

    guard !evaluateEnvelope(Double.infinity, 1.0, 1.0, 0.5).0 else { return nil }

    var state = SEED_CORR ^ 0x7007
    var recs: [UInt64] = []
    for i in UInt64(0)..<64 {
        let r = splitmix64Step(&state)
        let p = Int64(2 + (r % 96))
        let u = p * p
        let t = 3 * u - 2
        let excessId = t * t * t - 27 * u * (u - 1) * (u - 1)
        guard excessId == 9 * u - 8 && excessId >= 28 else { return nil }
        let marginC18 = 18 * ((u - 1) * (u - 1) * (u - 1)) - (u * u) * (9 * u - 8)
        guard marginC18 >= 38 else { return nil }
        recs.append((7 << 56) ^ (i << 48) ^ UInt64(bitPattern: excessId) ^ UInt64(bitPattern: marginC18))
    }
    return recs
}

func runK8() -> [UInt64]? {
    var prevSup: Double? = nil
    for k in 1...7 {
        let eps = 1.0 / Double(1 << k)
        let bnd = 2.0 * eps + eps * eps
        var supErr = 0.0
        for j in 0..<64 {
            let t = 2.0 * Double(j) / 64.0
            let a0 = 0.5 * (1.0 + cos(PI * t))
            let b0 = 0.5 * sin(PI * t)
            let r1 = 0.5 * (cos(2.0 * PI * t) + cos(3.0 * PI * t))
            let r2 = 0.5 * (sin(2.0 * PI * t) + sin(3.0 * PI * t))
            let fDeep = (a0 + eps * r1) * (a0 + eps * r1) + (b0 + eps * r2) * (b0 + eps * r2)
            let fOld = 0.5 * (1.0 + cos(PI * t))
            guard fDeep >= -1e-15 else { return nil }
            let (ok, err) = evaluateEnvelope(fDeep, fOld, eps, bnd + 1e-15)
            guard ok else { return nil }
            if err > supErr { supErr = err }
        }
        if let ps = prevSup { guard supErr < ps else { return nil } }
        prevSup = supErr
    }

    var state = SEED_CORR ^ 0x8008
    var recs: [UInt64] = []
    let dScale: Int64 = 100
    for i in UInt64(0)..<64 {
        let r1U = splitmix64Step(&state)
        let r2U = splitmix64Step(&state)
        let a0 = Int64(r1U % 141) - 70
        let b0 = Int64((r1U >> 12) % 141) - 70
        let r1 = Int64((r1U >> 24) % 141) - 70
        let r2 = Int64((r1U >> 36) % 141) - 70
        let e = 1 + Int64((r1U >> 48) % 50)
        let fDeep = (dScale * a0 + e * r1) * (dScale * a0 + e * r1) +
                    (dScale * b0 + e * r2) * (dScale * b0 + e * r2)
        let fOld = dScale * dScale * (a0 * a0 + b0 * b0)
        let bndInt = 2 * e * (dScale * dScale * dScale) + (e * e) * (dScale * dScale)
        guard fDeep >= 0 && abs(fDeep - fOld) <= bndInt else { return nil }

        let cd = 2 + Int64(r2U % 31)
        let cn = cd + 1 + Int64((r2U >> 16) % 32)
        let xNum = -(cn + cd)
        let xDen = 2 * cn
        let negVal = (xDen + xNum) * (xDen * cd + cn * xNum)
        guard negVal == -(cn * (cn - cd) * (cn - cd)) && negVal < 0 else { return nil }
        recs.append((8 << 56) ^ (i << 48) ^ UInt64(bitPattern: fDeep) ^ UInt64(bitPattern: -negVal))
    }
    return recs
}

func hex16(_ v: UInt64) -> String {
    let s = String(v, radix: 16)
    return "0x" + String(repeating: "0", count: max(0, 16 - s.count)) + s
}

func main() -> Int32 {
    let runners: [(String, () -> [UInt64]?)] = [
        ("K1", runK1), ("K2", runK2), ("K3", runK3), ("K4", runK4),
        ("K5", runK5), ("K6", runK6), ("K7", runK7), ("K8", runK8),
    ]
    var all: [UInt64] = []
    for (name, fn) in runners {
        guard let recs = fn() else {
            fputs("[FAIL] Correspondence Audit (Swift 6.4): \(name) failed\n", stderr)
            return 1
        }
        all.append(contentsOf: recs)
    }
    let xf = xorFold(all)
    let xr = xorFold(Array(all.reversed()))
    guard xf == xr && all.count == 402 else {
        fputs("[FAIL] Correspondence Audit (Swift 6.4): order invariance or count mismatch\n", stderr)
        return 2
    }
    let fnv = fnv1a64(all)
    print("[PASS] Correspondence Audit (Swift 6.4): 8/8 kernels K1..K8 (\(all.count) witnesses) xor=\(hex16(xf)) fnv=\(hex16(fnv))")
    return 0
}

exit(main())
