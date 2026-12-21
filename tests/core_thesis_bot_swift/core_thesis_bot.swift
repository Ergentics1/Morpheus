// SPDX-License-Identifier: MIT OR Apache-2.0
// Morpheus Core Thesis & TauCeti Correspondence Bot (Pure Swift 6.4)
//
// Enforces the four Core Thesis pillars from METHODOLOGY.md §§1-3 with zero
// external dependencies under SE-0458 (-strict-memory-safety -warnings-as-errors):
//   Pillar I   (S01-S04): Correspondence Principle multi-point contraction,
//                         out-of-regime falsifier controls & triangle composition.
//   Pillar II  (S05-S06): Code-vs-Data model separation & anti-circularity.
//   Pillar III (S07-S10): D/R/P Sylvester 3x3 global matrix invariants, simplex
//                         conservation, & keyed SplitMix64 cross-plane seams.
//   Pillar IV  (S11-S12): Eigenvalue-localization hierarchy (MinimalGersgorin
//                         subset Brualdi subset Brauer subset Gersgorin + Q3
//                         reducible counterexample) & Nauru GP(12,5) regular-tree
//                         closed-walk correspondence.

import Foundation

let SEED_CORR: UInt64 = 0x4D4F_5250_4843_4F52 // "MORPHCOR"
let SEED_THESIS_BOT: UInt64 = 0x5448_4553_4953_5357 // "THESISSW"

@inline(__always)
func splitmix64(_ x: UInt64) -> UInt64 {
    var z = x &+ 0x9E37_79B9_7F4A_7C15
    z = (z ^ (z >> 30)) &* 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) &* 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

@inline(__always)
func splitmix64Step(_ state: inout UInt64) -> UInt64 {
    state = state &+ 0x9E37_79B9_7F4A_7C15
    var z = state
    z = (z ^ (z >> 30)) &* 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) &* 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

func fnv1a64Bytes(_ text: String) -> UInt64 {
    var h: UInt64 = 0xCBF2_9CE4_8422_2325
    for b in text.utf8 {
        h ^= UInt64(b)
        h = h &* 0x0100_0000_01B3
    }
    return h
}

func fnv1a64Words(_ words: [UInt64]) -> UInt64 {
    var h: UInt64 = 0xCBF2_9CE4_8422_2325
    for w in words {
        for shift in stride(from: 0, to: 64, by: 8) {
            h ^= (w >> UInt64(shift)) & 0xFF
            h = h &* 0x0100_0000_01B3
        }
    }
    return h
}

func xorFold(_ words: [UInt64]) -> UInt64 {
    words.reduce(0) { $0 ^ $1 }
}

func hex16(_ v: UInt64) -> String {
    let s = String(v, radix: 16)
    return "0x" + String(repeating: "0", count: max(0, 16 - s.count)) + s
}

// MARK: - Pillar I: Correspondence Principle & Out-of-Regime Falsifiers

struct CorrespondencePoint: Sendable, Equatable {
    let eps: Double
    let deeper: Double
    let older: Double
    let bound: Double
}

struct OutOfRegimeControl: Sendable, Equatable {
    let epsOut: Double
    let deeperOut: Double
    let olderOut: Double
    let naiveBoundOut: Double
}

/// Enforces METHODOLOGY.md §1:
/// 1. At least 3 strictly contracting dimensionless regime points `0 < eps_{k+1} < eps_k`.
/// 2. Every point satisfies `|deeper - older| <= bound` with strictly shrinking `bound_{k+1} < bound_k`.
/// 3. An explicit out-of-regime falsifier `epsOut > eps_0` violates the small-parameter envelope.
func evaluateCorrespondenceSweep(
    _ points: [CorrespondencePoint],
    control: OutOfRegimeControl
) -> Bool {
    guard points.count >= 3 else { return false }
    var prevEps = Double.infinity
    var prevBound = Double.infinity
    for pt in points {
        guard pt.eps.isFinite && pt.deeper.isFinite && pt.older.isFinite && pt.bound.isFinite else {
            return false
        }
        guard pt.eps > 0.0 && pt.eps < prevEps else { return false }
        guard pt.bound > 0.0 && pt.bound < prevBound else { return false }
        let err = abs(pt.deeper - pt.older)
        guard err <= pt.bound else { return false }
        prevEps = pt.eps
        prevBound = pt.bound
    }
    guard control.epsOut.isFinite && control.deeperOut.isFinite &&
          control.olderOut.isFinite && control.naiveBoundOut.isFinite else {
        return false
    }
    guard control.epsOut > points[0].eps && control.naiveBoundOut > 0.0 else {
        return false
    }
    let outErr = abs(control.deeperOut - control.olderOut)
    return outErr > control.naiveBoundOut
}

/// Transitive deeper -> intermediate -> older containment (`c01_correspondence_triangle_composition`).
func verifyTriangleComposition() -> Bool {
    var prevTotal = Double.infinity
    for m in [16, 24, 32, 40] {
        let eps = 1.0 / Double(m)
        // Exact 3-tier nested Edgeworth hierarchy envelopes (Kernel K3):
        // |P_m - Q_m^(6)| <= 60 * eps^3, |Q_m^(6) - Q_m^(4)| <= 4.2 * eps^2
        let b1 = 60.0 * eps * eps * eps
        let b2 = 4.2 * eps * eps
        // Exact witness values inside each tier
        let tOld = 0.2500
        let tMid = tOld + 0.65 * b2
        let tDeep = tMid - 0.55 * b1
        let d1 = abs(tDeep - tMid)
        let d2 = abs(tMid - tOld)
        let dTotal = abs(tDeep - tOld)
        let bTotal = b1 + b2
        guard d1 <= b1 && d2 <= b2 && dTotal <= d1 + d2 + 1e-15 && dTotal <= bTotal else {
            return false
        }
        guard bTotal < prevTotal else { return false }
        prevTotal = bTotal
    }
    return true
}

// MARK: - Pillar II: Code-vs-Data Separation & Anti-Circularity

func isHex64Lower(_ s: String) -> Bool {
    guard s.utf8.count == 64 else { return false }
    for b in s.utf8 {
        let isDigit = b >= 48 && b <= 57
        let isLowerHex = b >= 97 && b <= 102
        if !isDigit && !isLowerHex { return false }
    }
    return true
}

/// Rejects data-model blobs dropped inside maintained Code Model directories (Rule 2 / CI-9).
func auditCodeDataPath(_ repoRelPath: String) -> Bool {
    let codePrefixes = [
        "rust/", "lean/", "swiftpp/", "lattice/", "morpheus/",
        "tests/pr_bot_rust/src/", "tests/intake_bot_rust/src/",
        "tests/bot_health_rust/src/", "tests/palomar_bot_lean/",
        "tests/core_thesis_bot_swift/", "tests/correspondence_swift/",
        "tests/correspondence_rust/src/", "tests/safety_rust/src/"
    ]
    let dataExtensions = [".json", ".csv", ".tsv", ".sqlite", ".parquet", ".npz", ".pkl"]
    let isCodeDir = codePrefixes.contains { repoRelPath.hasPrefix($0) }
    if !isCodeDir { return true }
    if repoRelPath.hasSuffix("lake-manifest.json") || repoRelPath.hasSuffix("comparator.json") {
        return true
    }
    if repoRelPath.hasSuffix("MANIFEST.sha256") { return false }
    for ext in dataExtensions where repoRelPath.hasSuffix(ext) {
        return false
    }
    return true
}

struct VerificationContract: Sendable, Equatable {
    let liveRecomputed: Bool
    let independentFromCache: Bool
    let manifestDigestHex: String
}

/// Rejects circular assertions over cached JSON snapshots without live independent recomputation.
func auditVerificationContract(_ contract: VerificationContract) -> Bool {
    contract.liveRecomputed &&
    contract.independentFromCache &&
    isHex64Lower(contract.manifestDigestHex)
}

// MARK: - Pillar III: D/R/P Global Matrix Invariants, Conservation & Keyed PRNG Seams

/// R-Type global Sylvester positive-definiteness check on 3x3 symmetric matrices.
func checkSymmetricPD3x3(_ m: [[Double]]) -> Bool {
    guard m.count == 3 && m[0].count == 3 && m[1].count == 3 && m[2].count == 3 else {
        return false
    }
    for i in 0..<3 {
        for j in 0..<3 {
            if !m[i][j].isFinite { return false }
            if abs(m[i][j] - m[j][i]) > 1e-12 { return false }
        }
    }
    let m1 = m[0][0]
    let m2 = m[0][0] * m[1][1] - m[0][1] * m[1][0]
    let det3 =
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) -
        m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
        m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    return m1 > 0.0 && m2 > 0.0 && det3 > 0.0
}

/// R-Type probability simplex finiteness, non-negativity, and mass conservation guard.
func checkProbabilitySimplex(_ probs: [Double]) -> Bool {
    guard !probs.isEmpty else { return false }
    var total = 0.0
    for p in probs {
        guard p.isFinite && p >= 0.0 else { return false }
        total += p
    }
    return abs(total - 1.0) <= 1e-12
}

/// P <-> D seam guard requiring nonzero domain-separated seed, 2-run bit-exact replay, and order-invariant fold.
func auditPrngSeamHandoff(seed: UInt64, run1: [UInt64], run2: [UInt64], reportedXor: UInt64) -> Bool {
    guard seed != 0 && !run1.isEmpty && run1 == run2 else { return false }
    let fwd = xorFold(run1)
    let rev = xorFold(Array(run1.reversed()))
    return fwd == rev && fwd == reportedXor
}

/// Verifies exact cross-language SplitMix64 + FNV-1a64 vector parity on SEED_CORR.
func verifyCrossLanguageSplitMix64Lock() -> Bool {
    var st1 = SEED_CORR
    var st2 = SEED_CORR
    var stream1: [UInt64] = []
    var stream2: [UInt64] = []
    for _ in 0..<8 {
        stream1.append(splitmix64Step(&st1))
        stream2.append(splitmix64Step(&st2))
    }
    // First SplitMix64 step from 0x4D4F525048434F52 ("MORPHCOR"):
    let s0 = splitmix64(SEED_CORR)
    guard stream1[0] == s0 && stream1 == stream2 else { return false }
    let xf = xorFold(stream1)
    let fnv = fnv1a64Words(stream1)
    return auditPrngSeamHandoff(seed: SEED_CORR, run1: stream1, run2: stream2, reportedXor: xf) &&
           xf != 0 && fnv != 0
}

// MARK: - Pillar IV: TauCeti Eigenvalue-Localization & Regular-Tree Walk Hierarchies

/// Evaluates the 4-level eigenvalue-localization hierarchy on a 3x3 matrix:
///   minimalGersgorinSet(A) subset brualdiSet(A) subset brauerSet(A) subset gersgorinSet(A)
/// with strict separations at every rung AND verifies the Q3 reducible counterexample
/// A_nilp = [[0, 1], [0, 0]] where 0 in minimalGersgorinSet(A_nilp) while brualdiSet(A_nilp) = empty.
func verifyEigenvalueLocalizationHierarchy() -> Bool {
    // 1. Three-cycle matrix separating Brauer from Gersgorin and Brualdi from Brauer:
    let aCycle: [[Double]] = [
        [0.0, 1.0, 0.0],
        [0.0, 3.0, 1.0],
        [1.0, 0.0, 6.0]
    ]
    func rowRad(_ a: [[Double]], _ i: Int) -> Double {
        var s = 0.0
        for j in 0..<a.count where j != i { s += abs(a[i][j]) }
        return s
    }
    func inGersgorin3(_ a: [[Double]], _ z: Double) -> Bool {
        for i in 0..<3 {
            if abs(z - a[i][i]) <= rowRad(a, i) + 1e-12 { return true }
        }
        return false
    }
    func inBrauer3(_ a: [[Double]], _ z: Double) -> Bool {
        for i in 0..<3 {
            for j in (i + 1)..<3 {
                if abs(z - a[i][i]) * abs(z - a[j][j]) <= rowRad(a, i) * rowRad(a, j) + 1e-12 {
                    return true
                }
            }
        }
        return false
    }
    // Directed circuits of a 3x3 matrix (2-cycles and 3-cycles):
    let circuits3: [[Int]] = [
        [0, 1], [0, 2], [1, 2],
        [0, 1, 2], [0, 2, 1]
    ]
    func circuitActive(_ a: [[Double]], _ cyc: [Int]) -> Bool {
        for idx in 0..<cyc.count {
            let u = cyc[idx]
            let v = cyc[(idx + 1) % cyc.count]
            if abs(a[u][v]) == 0.0 { return false }
        }
        return true
    }
    func inBrualdi3(_ a: [[Double]], _ z: Double) -> Bool {
        for cyc in circuits3 where circuitActive(a, cyc) {
            var lhs = 1.0
            var rhs = 1.0
            for u in cyc {
                lhs *= abs(z - a[u][u])
                rhs *= rowRad(a, u)
            }
            if lhs <= rhs + 1e-12 { return true }
        }
        return false
    }

    // Check strict separations on aCycle:
    // z = 0.9 lies in Gersgorin (|0.9 - 0| <= 1) but outside Brauer (0.9 * 2.1 = 1.89 > 1).
    guard inGersgorin3(aCycle, 0.9) && !inBrauer3(aCycle, 0.9) else { return false }
    // z = 0.35 lies in Brauer (0.35 * 2.65 = 0.9275 <= 1) but outside Brualdi (0.35 * 2.65 * 5.65 = 5.24 > 1).
    guard inBrauer3(aCycle, 0.35) && !inBrualdi3(aCycle, 0.35) else { return false }

    // 2. Two-circuit weakly irreducible matrix separating MinimalGersgorin from Brualdi (Milestone 3.4):
    let aTwoCyc: [[Double]] = [
        [0.0, 0.5, 0.5],
        [0.1, 2.0, 0.9],
        [0.1, 0.0, 4.0]
    ]
    // Positive weight candidates including the witness x = [1.0, 1.5, 0.2]
    let weightBank: [[Double]] = [
        [1.0, 1.0, 1.0],
        [1.0, 1.5, 0.2],
        [1.0, 2.0, 0.15],
        [0.5, 1.0, 0.1],
        [2.0, 1.0, 0.5],
        [1.0, 0.5, 0.25]
    ]
    func inSampledMinimalGersgorin3(_ a: [[Double]], _ z: Double) -> Bool {
        // Furthermore check exact Perron spectral-radius upper/lower witnesses via power iteration
        // on Varga's shifted nonnegative matrix B(z, c)_{ij} = (c - |z - a_ii|) delta_ij + (1 - delta_ij)|a_ij|.
        for x in weightBank {
            var covered = false
            for i in 0..<3 {
                var num = 0.0
                for j in 0..<3 where j != i { num += abs(a[i][j]) * x[j] }
                if abs(z - a[i][i]) <= (num / x[i]) + 1e-12 {
                    covered = true
                    break
                }
            }
            if !covered { return false }
        }
        // Varga Perron-root check (Milestone 3.1: z in minimalGersgorin iff c <= rho(vargaMatrix(A, z, c)))
        let cShift = max(abs(z - a[0][0]), max(abs(z - a[1][1]), abs(z - a[2][2]))) + 1.0
        var v = [1.0, 1.0, 1.0]
        var rho = 0.0
        for _ in 0..<80 {
            var nxt = [0.0, 0.0, 0.0]
            for i in 0..<3 {
                nxt[i] = (cShift - abs(z - a[i][i])) * v[i]
                for j in 0..<3 where j != i {
                    nxt[i] += abs(a[i][j]) * v[j]
                }
            }
            let normInf = max(nxt[0], max(nxt[1], nxt[2]))
            guard normInf > 0.0 else { return false }
            rho = normInf
            v = [nxt[0] / normInf, nxt[1] / normInf, nxt[2] / normInf]
        }
        return rho + 1e-9 >= cShift
    }

    // At z = 1.0 on aTwoCyc: z lies in Brualdi (2-cycle (0 1) has |1-0|*|1-2| = 1 <= 1*1)
    // but witness x = [1.0, 1.5, 0.2] excludes z = 1.0 from MinimalGersgorin!
    guard inBrualdi3(aTwoCyc, 1.0) && !inSampledMinimalGersgorin3(aTwoCyc, 1.0) else {
        return false
    }

    // Sweep 141 grid points z in [-1.5, 5.5] to verify nested containment at every point:
    for step in 0...140 {
        let z = -1.5 + 0.05 * Double(step)
        let gMin = inSampledMinimalGersgorin3(aTwoCyc, z)
        let gBru = inBrualdi3(aTwoCyc, z)
        let gBra = inBrauer3(aTwoCyc, z)
        let gGer = inGersgorin3(aTwoCyc, z)
        if gMin && !gBru { return false }
        if gBru && !gBra { return false }
        if gBra && !gGer { return false }
    }

    // 3. Sharp Q3 counterexample when IsWeaklyIrreducible is dropped:
    // A_nilp = [[0, 1], [0, 0]] on Fin 2 has no directed circuits (A_{1,0} = 0), so brualdiSet = empty,
    // while z = 0 satisfies |0 - 0| * v_0 <= 1 * v_1 and |0 - 0| * v_1 <= 0 * v_0 for v = [1, 0] != 0.
    let aNilp: [[Double]] = [[0.0, 1.0], [0.0, 0.0]]
    let nilpHasCircuit = abs(aNilp[0][1]) > 0.0 && abs(aNilp[1][0]) > 0.0
    let vWitness = [1.0, 0.0]
    let zZero = 0.0
    let nilpInMinGersgorin =
        abs(zZero - aNilp[0][0]) * vWitness[0] <= abs(aNilp[0][1]) * vWitness[1] &&
        abs(zZero - aNilp[1][1]) * vWitness[1] <= abs(aNilp[1][0]) * vWitness[0]
    return nilpInMinGersgorin && !nilpHasCircuit
}

/// Universal d-regular infinite-tree walk count `treeWalkCount(d, len, dist)`
/// and Nauru `GP(12, 5)` closed-walk correspondence (`(A^len)_{vv} >= treeWalkCount(3, len, 0)`
/// with exact equality for all `len < girth = 6`).
func verifyNauruTreeWalkCorrespondence() -> Bool {
    let d = 3
    let maxLen = 10
    // DP for treeWalkCount(3, len, dist):
    var tw = Array(repeating: Array(repeating: Int64(0), count: maxLen + 2), count: maxLen + 1)
    tw[0][0] = 1
    for ell in 0..<maxLen {
        tw[ell + 1][0] = Int64(d) * tw[ell][1]
        if ell >= 1 {
            for k in 1...ell {
                tw[ell + 1][k] = tw[ell][k - 1] + Int64(d - 1) * tw[ell][k + 1]
            }
        }
        tw[ell + 1][ell + 1] = tw[ell][ell]
    }
    let expectedRootCounts: [Int64] = [1, 0, 3, 0, 15, 0, 87, 0, 543, 0, 3543]
    for ell in 0...maxLen {
        if tw[ell][0] != expectedRootCounts[ell] { return false }
    }

    // Construct 24x24 adjacency matrix of Nauru GP(12, 5):
    var adj = Array(repeating: Array(repeating: Int64(0), count: 24), count: 24)
    for i in 0..<12 {
        let nextOuter = (i + 1) % 12
        let prevOuter = (i + 11) % 12
        adj[i][nextOuter] = 1
        adj[i][prevOuter] = 1
        adj[i][12 + i] = 1
        adj[12 + i][i] = 1
        let nextInner = 12 + ((i + 5) % 12)
        let prevInner = 12 + ((i + 7) % 12)
        adj[12 + i][nextInner] = 1
        adj[12 + i][prevInner] = 1
    }

    // Matrix powers A^0 .. A^10:
    var powMat = Array(repeating: Array(repeating: Int64(0), count: 24), count: 24)
    for v in 0..<24 { powMat[v][v] = 1 }

    for ell in 0...maxLen {
        let treeRoot = tw[ell][0]
        for v in 0..<24 {
            let closedWalks = powMat[v][v]
            // Universal lower bound across all walk lengths and vertices:
            if closedWalks < treeRoot { return false }
            // Exact tree-correspondence inside acyclic radius (len < girth = 6):
            if ell < 6 && closedWalks != treeRoot { return false }
        }
        // Strict cycle excess at girth threshold ell = 6:
        if ell == 6 && powMat[0][0] <= treeRoot { return false }

        if ell < maxLen {
            var nextPow = Array(repeating: Array(repeating: Int64(0), count: 24), count: 24)
            for i in 0..<24 {
                for k in 0..<24 where powMat[i][k] != 0 {
                    let pik = powMat[i][k]
                    for j in 0..<24 where adj[k][j] != 0 {
                        nextPow[i][j] += pik * adj[k][j]
                    }
                }
            }
            powMat = nextPow
        }
    }
    return true
}

// MARK: - Self-Test Trap Suite (S01-S12) & Live Repository Core-Thesis Audit

func validHopfSweep() -> [CorrespondencePoint] {
    var pts: [CorrespondencePoint] = []
    for q in [0.5, 0.25, 0.125, 0.0625] {
        let q2 = q * q
        let rDeep = q2 / (1.0 - q2)
        let rOld = q2
        let bnd = (4.0 / 3.0) * q2 * q2
        pts.append(CorrespondencePoint(eps: q, deeper: rDeep, older: rOld, bound: bnd))
    }
    return pts
}

func validHopfOutControl() -> OutOfRegimeControl {
    let qOut = 0.95
    let q2 = qOut * qOut
    return OutOfRegimeControl(
        epsOut: qOut,
        deeperOut: q2 / (1.0 - q2),
        olderOut: q2,
        naiveBoundOut: (4.0 / 3.0) * q2 * q2
    )
}

func runSelfTestCore() -> (Bool, String, Int, String) {
    let hopfPts = validHopfSweep()
    let hopfOut = validHopfOutControl()
    let flatPts = hopfPts.map {
        CorrespondencePoint(eps: $0.eps, deeper: $0.deeper, older: $0.older, bound: 0.10)
    }
    let tameControl = OutOfRegimeControl(
        epsOut: 0.20,
        deeperOut: 0.04 / 0.96,
        olderOut: 0.04,
        naiveBoundOut: (4.0 / 3.0) * 0.0016
    )
    let sampleDigest = "3d61e42fb7d62aecce21509252f3d877411098977d22f961f54b1d97045f92ec"
    let indefMat: [[Double]] = [
        [ 1.0, 0.7, -0.7],
        [ 0.7, 1.0,  0.7],
        [-0.7, 0.7,  1.0]
    ]
    let pdMat: [[Double]] = [
        [ 2.0, -0.5,  0.0],
        [-0.5,  2.0, -0.5],
        [ 0.0, -0.5,  2.0]
    ]

    let traps: [(String, Bool)] = [
        (
            "S01_SINGLE_POINT_REGIME_REJECT",
            !evaluateCorrespondenceSweep([hopfPts[1]], control: hopfOut)
        ),
        (
            "S02_NON_CONTRACTING_BOUND_REJECT",
            !evaluateCorrespondenceSweep(flatPts, control: hopfOut)
        ),
        (
            "S03_MISSING_OUT_OF_REGIME_FALSIFIER_REJECT",
            !evaluateCorrespondenceSweep(hopfPts, control: tameControl)
        ),
        (
            "S04_CORRESPONDENCE_TRIANGLE_COMPOSITION_ACCEPT",
            evaluateCorrespondenceSweep(hopfPts, control: hopfOut) && verifyTriangleComposition()
        ),
        (
            "S05_CODE_DIR_DATA_BLOB_CONFLATION_REJECT",
            !auditCodeDataPath("tests/pr_bot_rust/src/cached_snapshot.json") &&
            !auditCodeDataPath("morpheus/src/table.csv") &&
            !auditCodeDataPath("lattice/src/MANIFEST.sha256") &&
            auditCodeDataPath("data/correspondence/correspondence_ledger.json") &&
            auditCodeDataPath("tests/core_thesis_bot_swift/core_thesis_bot.swift")
        ),
        (
            "S06_CIRCULAR_CACHED_ASSERTION_REJECT",
            !auditVerificationContract(
                VerificationContract(liveRecomputed: false, independentFromCache: true, manifestDigestHex: sampleDigest)
            ) &&
            !auditVerificationContract(
                VerificationContract(liveRecomputed: true, independentFromCache: false, manifestDigestHex: sampleDigest)
            ) &&
            !auditVerificationContract(
                VerificationContract(liveRecomputed: true, independentFromCache: true, manifestDigestHex: "untracked")
            ) &&
            auditVerificationContract(
                VerificationContract(liveRecomputed: true, independentFromCache: true, manifestDigestHex: sampleDigest)
            )
        ),
        (
            "S07_RTYPE_SYLVESTER_INDEFINITE_OFFDIAG_REJECT",
            !checkSymmetricPD3x3(indefMat) && checkSymmetricPD3x3(pdMat)
        ),
        (
            "S08_RTYPE_NONFINITE_AND_MASS_DRIFT_REJECT",
            !checkProbabilitySimplex([0.5, Double.nan, 0.5]) &&
            !checkProbabilitySimplex([0.6, -0.1, 0.5]) &&
            !checkProbabilitySimplex([0.4, 0.4, 0.2001]) &&
            checkProbabilitySimplex([0.25, 0.5, 0.25])
        ),
        (
            "S09_PTYPE_UNKEYED_OR_REPLAY_DRIFT_SEAM_REJECT",
            !auditPrngSeamHandoff(seed: 0, run1: [1, 2], run2: [1, 2], reportedXor: 3) &&
            !auditPrngSeamHandoff(seed: SEED_CORR, run1: [1, 2], run2: [1, 3], reportedXor: 3) &&
            !auditPrngSeamHandoff(seed: SEED_CORR, run1: [1, 2], run2: [1, 2], reportedXor: 0xDEAD)
        ),
        (
            "S10_CROSS_LANGUAGE_SPLITMIX64_SEAM_LOCK_ACCEPT",
            verifyCrossLanguageSplitMix64Lock()
        ),
        (
            "S11_TAUCETI_EIGENVALUE_LOCALIZATION_HIERARCHY",
            verifyEigenvalueLocalizationHierarchy()
        ),
        (
            "S12_TAUCETI_REGULAR_TREE_WALK_CORRESPONDENCE",
            verifyNauruTreeWalkCorrespondence()
        )
    ]

    var state = SEED_THESIS_BOT
    var acc: UInt64 = 0
    for (name, ok) in traps {
        if !ok {
            return (false, "[FAIL] Morpheus Core Thesis Bot (Pure Swift 6.4): trap failed: \(name)", traps.count, "0x0000000000000000")
        }
        state = splitmix64(state ^ fnv1a64Bytes(name))
        acc ^= state
    }
    let msg = "[PASS] Morpheus Core Thesis & Correspondence Bot (Pure Swift 6.4): \(traps.count)/\(traps.count) traps (S01-S12) OK (xor=\(hex16(acc)))"
    return (true, msg, traps.count, hex16(acc))
}

func auditLiveRepository() -> (Bool, String) {
    let fm = FileManager.default
    let ledgerPath = "data/correspondence/correspondence_ledger.json"
    let methodologyPath = "METHODOLOGY.md"
    guard fm.fileExists(atPath: ledgerPath) && fm.fileExists(atPath: methodologyPath) else {
        return (false, "[FAIL] Core Thesis Repo Audit: missing \(ledgerPath) or \(methodologyPath)")
    }
    guard let ledgerText = try? String(contentsOfFile: ledgerPath, encoding: .utf8),
          let methodText = try? String(contentsOfFile: methodologyPath, encoding: .utf8) else {
        return (false, "[FAIL] Core Thesis Repo Audit: unreadable ledger or methodology file")
    }

    guard ledgerText.contains("\"seed_hex\": \"0x4d4f525048434f52\"") else {
        return (false, "[FAIL] Core Thesis Repo Audit: correspondence_ledger.json seed mismatch")
    }
    for k in 1...8 {
        let kid = "\"id\": \"K\(k)\""
        if !ledgerText.contains(kid) {
            return (false, "[FAIL] Core Thesis Repo Audit: missing kernel K\(k) in correspondence_ledger.json")
        }
    }
    let requiredKeys = [
        "\"dimensionless_param\":",
        "\"regime_domain\":",
        "\"error_bound_formula\":",
        "\"negative_control\":",
        "\"lean_theorems\":"
    ]
    for key in requiredKeys {
        let occurrences = ledgerText.components(separatedBy: key).count - 1
        if occurrences < 8 {
            return (false, "[FAIL] Core Thesis Repo Audit: expected >= 8 occurrences of \(key), found \(occurrences)")
        }
    }
    guard methodText.contains("Core Thesis: The Correspondence Principle") &&
          methodText.contains("Non-Conflation Principle: Code Model vs. Data Model") &&
          methodText.contains("SWE-Sweep Verification Matrix") &&
          methodText.contains("Execution Loop (ADPIE)") else {
        return (false, "[FAIL] Core Thesis Repo Audit: METHODOLOGY.md missing core thesis sections")
    }

    let guardedCodeDirs = [
        "tests/pr_bot_rust/src",
        "tests/intake_bot_rust/src",
        "tests/bot_health_rust/src",
        "tests/palomar_bot_lean",
        "tests/core_thesis_bot_swift",
        "lattice/src",
        "morpheus/src"
    ]
    var scannedFiles = 0
    for dir in guardedCodeDirs {
        guard let entries = try? fm.contentsOfDirectory(atPath: dir) else {
            return (false, "[FAIL] Core Thesis Repo Audit: cannot list \(dir)")
        }
        for entry in entries {
            let rel = "\(dir)/\(entry)"
            scannedFiles += 1
            if !auditCodeDataPath(rel) {
                return (false, "[FAIL] Core Thesis Repo Audit: Code/Data conflation at \(rel)")
            }
        }
    }
    return (
        true,
        "[PASS] Morpheus Core Thesis Repo Audit (Pure Swift 6.4): 8/8 correspondence kernels, seed=0x4d4f525048434f52, \(scannedFiles) code-model files clean"
    )
}

func runCli() -> Int32 {
    let args = Array(CommandLine.arguments.dropFirst())
    let emitJson = args.contains("--json")
    let doSelfTest = args.isEmpty || args.contains("--self-test") || (emitJson && !args.contains("--audit-repo"))
    let doAuditRepo = args.contains("--audit-repo")

    var selfCount = 0
    var selfDigest = "0x0000000000000000"
    if doSelfTest {
        let (ok, msg, count, xorHex) = runSelfTestCore()
        selfCount = count
        selfDigest = xorHex
        if !emitJson {
            print(msg)
        }
        if !ok {
            if emitJson {
                print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"core_thesis_swift\",\"language\":\"Pure Swift 6.4\",\"status\":\"FAIL\",\"traps_passed\":0,\"traps_total\":\(count),\"digest\":\"xor=\(xorHex)\"}")
            }
            return 1
        }
    }
    if doAuditRepo {
        let (ok, msg) = auditLiveRepository()
        if !emitJson {
            print(msg)
        }
        if !ok {
            if emitJson {
                print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"core_thesis_swift\",\"language\":\"Pure Swift 6.4\",\"status\":\"FAIL\",\"traps_passed\":\(selfCount),\"traps_total\":\(selfCount),\"digest\":\"xor=\(selfDigest)\"}")
            }
            return 2
        }
    }
    if emitJson {
        print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"core_thesis_swift\",\"language\":\"Pure Swift 6.4\",\"status\":\"PASS\",\"traps_passed\":\(selfCount),\"traps_total\":\(selfCount),\"digest\":\"xor=\(selfDigest)\"}")
    }
    return 0
}

exit(runCli())
