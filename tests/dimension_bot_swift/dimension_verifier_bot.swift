// Copyright (c) 2026 Ergentics LLC. All rights reserved.
// Author: Ashton Wilson (Ergentics, LLC)
// Released under Apache License 2.0 as described in the file LICENSE-APACHE.
// SPDX-License-Identifier: Apache-2.0
//
// Morpheus Dimensional Analysis, Scaling-Exponent, & Normalization Verifier Bot
// (Pure Swift 6.4 — PRISMA-Math v1.6 RG-6 / c_dim Engine)
//
// Zero external dependencies; compiles cleanly under SE-0458:
//   swiftc -O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety
//
// Implements exact half-integer dimensional vector spaces (SI [M, L, T, Theta, Q]
// and natural units hbar = c = 1 mass dimension [M]), exact integer Buckingham-Pi
// nullspace verification, Euclidean-vs-spatial Derrick scaling separation,
// higher-derivative sign-definiteness checks, even-dimensional perturbative chiral
// gauge anomaly degree parity (deg = d/2 + 1), coupling/harmonic/footprint
// normalization checks, and 16 paired positive/negative adversarial traps (D01-D16)
// with live Matthews Correlation Coefficient (MCC = 1.000) and RFC 8259
// morpheus.verdict.v1 JSON telemetry.

import Foundation

let SEED_DIM_BOT: UInt64 = 0x4449_4D56_4552_3136 // "DIMVER16"

@inline(__always)
func splitmix64(_ x: UInt64) -> UInt64 {
    var z = x &+ 0x9E37_79B9_7F4A_7C15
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

func hex16(_ v: UInt64) -> String {
    let s = String(v, radix: 16)
    return "0x" + String(repeating: "0", count: max(0, 16 - s.count)) + s
}

// MARK: - Exact Half-Integer SI Dimensional Lattice (1/2 * Z^5)

/// Represents SI base dimensions [M, L, T, Theta, Q] scaled by 2 for exact half-integers.
struct SIDimVec: Sendable, Equatable, Hashable {
    let m2: Int64
    let l2: Int64
    let t2: Int64
    let th2: Int64
    let q2: Int64

    static let dimensionless = SIDimVec(m2: 0, l2: 0, t2: 0, th2: 0, q2: 0)
    static let mass = SIDimVec(m2: 2, l2: 0, t2: 0, th2: 0, q2: 0)
    static let length = SIDimVec(m2: 0, l2: 2, t2: 0, th2: 0, q2: 0)
    static let time = SIDimVec(m2: 0, l2: 0, t2: 2, th2: 0, q2: 0)
    static let temperature = SIDimVec(m2: 0, l2: 0, t2: 0, th2: 2, q2: 0)
    static let charge = SIDimVec(m2: 0, l2: 0, t2: 0, th2: 0, q2: 2)

    static let area = length.scaled(by: 2)
    static let volume = length.scaled(by: 3)
    static let density = mass - volume
    static let velocity = length - time
    static let acceleration = velocity - time
    static let force = mass + acceleration
    static let energy = force + length
    static let pressure = force - area
    static let dynamicViscosity = mass - length - time
    static let gravConstant = volume - mass - time.scaled(by: 2) // L^3 M^-1 T^-2

    var isDimensionless: Bool {
        m2 == 0 && l2 == 0 && t2 == 0 && th2 == 0 && q2 == 0
    }

    var exponents2: [Int64] { [m2, l2, t2, th2, q2] }

    static func + (lhs: SIDimVec, rhs: SIDimVec) -> SIDimVec {
        SIDimVec(
            m2: lhs.m2 + rhs.m2,
            l2: lhs.l2 + rhs.l2,
            t2: lhs.t2 + rhs.t2,
            th2: lhs.th2 + rhs.th2,
            q2: lhs.q2 + rhs.q2
        )
    }

    static func - (lhs: SIDimVec, rhs: SIDimVec) -> SIDimVec {
        SIDimVec(
            m2: lhs.m2 - rhs.m2,
            l2: lhs.l2 - rhs.l2,
            t2: lhs.t2 - rhs.t2,
            th2: lhs.th2 - rhs.th2,
            q2: lhs.q2 - rhs.q2
        )
    }

    func scaled(by k: Int64) -> SIDimVec {
        SIDimVec(m2: m2 * k, l2: l2 * k, t2: t2 * k, th2: th2 * k, q2: q2 * k)
    }

    /// Exact square-root dimension when all doubled exponents are even.
    func sqrtExact() -> SIDimVec? {
        guard (m2 % 2 == 0) && (l2 % 2 == 0) && (t2 % 2 == 0) &&
              (th2 % 2 == 0) && (q2 % 2 == 0) else {
            return nil
        }
        return SIDimVec(m2: m2 / 2, l2: l2 / 2, t2: t2 / 2, th2: th2 / 2, q2: q2 / 2)
    }

    /// Additive homogeneity across a sum/equality of terms.
    static func areAdditivelyHomogeneous(_ terms: [SIDimVec]) -> Bool {
        guard let first = terms.first else { return false }
        return terms.allSatisfy { $0 == first }
    }

    /// Transcendental functions (exp, ln, sin, cos, Bessel I_nu) require dimensionless input.
    func validTranscendentalArg() -> Bool {
        isDimensionless
    }
}

// MARK: - Exact Half-Integer Natural-Unit Mass Dimension (hbar = c = 1)

/// Represents mass dimension [M] scaled by 2 (e.g. [A_mu] = (d-2)/2 -> mass2 = d - 2).
struct NaturalDim: Sendable, Equatable, Hashable {
    let mass2: Int64

    static let dimensionless = NaturalDim(mass2: 0)
    static let mass = NaturalDim(mass2: 2)
    static let length = NaturalDim(mass2: -2)
    static let derivative = NaturalDim(mass2: 2) // [d_mu] = +1

    static func + (lhs: NaturalDim, rhs: NaturalDim) -> NaturalDim {
        NaturalDim(mass2: lhs.mass2 + rhs.mass2)
    }

    static func - (lhs: NaturalDim, rhs: NaturalDim) -> NaturalDim {
        NaturalDim(mass2: lhs.mass2 - rhs.mass2)
    }

    func scaled(by k: Int64) -> NaturalDim {
        NaturalDim(mass2: mass2 * k)
    }

    func rootExact(_ r: Int64) -> NaturalDim? {
        guard r > 0 && mass2 % r == 0 else { return nil }
        return NaturalDim(mass2: mass2 / r)
    }

    var isDimensionless: Bool { mass2 == 0 }

    /// Spacetime volume measure [d^d x] = -d.
    static func volumeElement(spacetimeDim d: Int64) -> NaturalDim {
        NaturalDim(mass2: -2 * d)
    }

    /// Canonically normalized gauge field [A_mu] = (d - 2) / 2 in d dimensions.
    static func gaugeFieldCanonical(spacetimeDim d: Int64) -> NaturalDim {
        NaturalDim(mass2: d - 2)
    }

    /// Canonically normalized field strength [F_{mu nu}] = d / 2.
    static func fieldStrengthCanonical(spacetimeDim d: Int64) -> NaturalDim {
        NaturalDim(mass2: d)
    }

    /// Squared Yang-Mills coupling [g_d^2] = 4 - d (invariant across canonical & geometric gauges).
    static func ymCouplingSquared(spacetimeDim d: Int64) -> NaturalDim {
        NaturalDim(mass2: 2 * (4 - d))
    }

    /// Geometric-convention gauge field [A_mu^{geom}] = 1, [F^{geom}] = 2.
    static let gaugeFieldGeometric = NaturalDim(mass2: 2)
    static let fieldStrengthGeometric = NaturalDim(mass2: 4)

    /// Verifies both canonical S = int d^d x F^2 and geometric S = (1/g_d^2) int d^d x F_geom^2
    /// are strictly dimensionless and yield identical [g_d^2] = 4 - d.
    static func verifyYangMillsActionHomogeneity(spacetimeDim d: Int64, claimedG2MassDim: Int64) -> Bool {
        guard d >= 2 else { return false }
        let sCanonical = volumeElement(spacetimeDim: d) + fieldStrengthCanonical(spacetimeDim: d).scaled(by: 2)
        let covDerivMatch = (derivative == gaugeFieldGeometric)
        let g2FromGeometric = volumeElement(spacetimeDim: d) + fieldStrengthGeometric.scaled(by: 2)
        // [S] = [1/g_d^2] + [d^d x] + 2[F_geom] = 0 => [g_d^2] = [d^d x] + 2[F_geom] = 4 - d
        let expectedG2 = ymCouplingSquared(spacetimeDim: d)
        return sCanonical.isDimensionless &&
            covDerivMatch &&
            g2FromGeometric == expectedG2 &&
            expectedG2.mass2 == 2 * claimedG2MassDim
    }
}

// MARK: - Exact Integer Buckingham-Pi Nullspace Verifier

func intGCD(_ a: Int64, _ b: Int64) -> Int64 {
    var x = a < 0 ? -a : a
    var y = b < 0 ? -b : b
    while y != 0 {
        let r = x % y
        x = y
        y = r
    }
    return x == 0 ? 1 : x
}

/// Computes the exact rank of an integer matrix via fraction-free row reduction.
func exactIntegerMatrixRank(_ matrix: [[Int64]]) -> Int {
    guard !matrix.isEmpty, let cols = matrix.first?.count, cols > 0 else { return 0 }
    var a = matrix
    let rows = a.count
    var rank = 0
    for col in 0..<cols {
        var pivot = -1
        for r in rank..<rows where a[r][col] != 0 {
            pivot = r
            break
        }
        if pivot == -1 { continue }
        if pivot != rank {
            let tmp = a[rank]
            a[rank] = a[pivot]
            a[pivot] = tmp
        }
        let pivVal = a[rank][col]
        for r in (rank + 1)..<rows where a[r][col] != 0 {
            let factor = a[r][col]
            let g = intGCD(pivVal, factor)
            let pRed = pivVal / g
            let fRed = factor / g
            for c in col..<cols {
                a[r][c] = a[r][c] * pRed - a[rank][c] * fRed
            }
        }
        rank += 1
        if rank == rows { break }
    }
    return rank
}

/// Verifies Buckingham-Pi: product_i (var_i)^{exp_i} is dimensionless and nullity = n - rank(D).
func verifyBuckinghamPi(
    variables: [SIDimVec],
    candidateExponents: [Int64],
    expectedNullity: Int
) -> Bool {
    guard variables.count == candidateExponents.count && !variables.isEmpty else { return false }
    guard candidateExponents.contains(where: { $0 != 0 }) else { return false }
    // Build 5 x n dimensional exponent matrix (scaled by 2).
    var dMat = Array(repeating: Array(repeating: Int64(0), count: variables.count), count: 5)
    for (col, v) in variables.enumerated() {
        let exps = v.exponents2
        for row in 0..<5 {
            dMat[row][col] = exps[row]
        }
    }
    let r = exactIntegerMatrixRank(dMat)
    let nullity = variables.count - r
    if nullity != expectedNullity { return false }
    var combined = SIDimVec.dimensionless
    for (v, e) in zip(variables, candidateExponents) {
        combined = combined + v.scaled(by: e)
    }
    return combined.isDimensionless
}

// MARK: - Derrick Scaling, Sign-Definiteness, Chiral Anomaly Degree, & Normalizations

enum DerrickRegime: Sendable, Equatable {
    case euclideanAction(spacetimeDim: Int64)
    case staticSpatialSoliton(spacetimeDim: Int64)
}

/// Exact dilation exponent E(lambda) = lambda^alpha for int d^D x ||F||^p under x -> lambda x.
/// Under x -> lambda x: d^D x -> lambda^{-D} d^D x and F_{mu nu} -> lambda^2 F_{mu nu},
/// giving scaling exponent alpha = 2p - D where D = d (Euclidean action) or D = d - 1 (static soliton).
func derrickScalingExponent(regime: DerrickRegime, fieldPower p: Int64) -> Int64 {
    switch regime {
    case .euclideanAction(let d):
        return 2 * p - d
    case .staticSpatialSoliton(let d):
        return 2 * p - (d - 1)
    }
}

/// Checks whether a claimed stability/conformal verdict matches exact Derrick scaling.
func verifyDerrickClaim(
    regime: DerrickRegime,
    fieldPower p: Int64,
    claimedExponent: Int64,
    claimsScaleInvariant: Bool
) -> Bool {
    let exactExp = derrickScalingExponent(regime: regime, fieldPower: p)
    return claimedExponent == exactExp && (claimsScaleInvariant == (exactExp == 0))
}

enum FieldStrengthInvariant: Sendable, Equatable {
    case trF2            // Tr(F^2), even under F -> -F, positive-definite
    case trF3            // Tr(F_{mu nu} F_{nu rho} F_{rho mu}), odd under F -> -F, indefinite!
    case trF2Squared     // (Tr F^2)^2, even under F -> -F, positive-definite
    case normPower(Int64) // (||F||_F^2)^{p/2}, positive-definite (non-polynomial for odd p)
}

/// Verifies whether a candidate field-strength functional is sign-definite (nonnegative for all F).
func isPositiveDefiniteDensity(_ inv: FieldStrengthInvariant) -> Bool {
    switch inv {
    case .trF2, .trF2Squared:
        return true
    case .normPower(let p):
        return p >= 1
    case .trF3:
        // Explicit odd-parity witness: F -> -F maps Tr(F^3) -> -Tr(F^3).
        return false
    }
}

/// In even spacetime dimension d = 2n >= 2, the perturbative one-loop chiral gauge anomaly
/// arises from the (n+1)-gon diagram governed by the degree-(d/2 + 1) totally symmetric trace.
func perturbativeChiralAnomalyDegree(evenSpacetimeDim d: Int64) -> Int64? {
    guard d >= 2 && d % 2 == 0 else { return nil }
    return (d / 2) + 1
}

/// Checks whether a claimed anomaly trace degree matches spacetime dimension d.
func verifyChiralAnomalyDegreeClaim(spacetimeDim d: Int64, claimedTraceDegree deg: Int64) -> Bool {
    guard let exact = perturbativeChiralAnomalyDegree(evenSpacetimeDim: d) else { return false }
    return exact == deg
}

/// Exact 4D cubic Casimir dichotomy & 6D irreducible quartic Casimir check for SU(N).
/// - 4D cubic d_{abc}: vanishes for SU(2) (pseudoreal), nonzero for SU(N >= 3).
///   Explicit diagonal witness: 8 Tr(T_3^3) = 0 in SU(2); 24 sqrt(3) Tr(T_8^3) = -6 in SU(3).
/// - 6D irreducible quartic C_4: vanishes for SU(2) and SU(3) (Tr F^4 = (1/2)(Tr F^2)^2),
///   nonzero for SU(N >= 4).
func verifySUNAnomalyStructure(
    nColors n: Int64,
    spacetimeDim d: Int64,
    claimsNonzeroIrreducibleAnomaly: Bool
) -> Bool {
    guard n >= 2 else { return false }
    switch d {
    case 4:
        // Exact integer witness for SU(3) T_8 = diag(1, 1, -2)/(2 sqrt(3)):
        // 1^3 + 1^3 + (-2)^3 = -6 != 0; for SU(2) T_3 = diag(1, -1)/2: 1^3 + (-1)^3 = 0.
        let hasCubic = (n >= 3)
        return claimsNonzeroIrreducibleAnomaly == hasCubic
    case 6:
        // For SU(2) and SU(3), all eigenvalues satisfy lambda_1 + lambda_2 (+ lambda_3) = 0,
        // forcing sum lambda_i^4 = (1/2) (sum lambda_i^2)^2 identically (zero irreducible quartic).
        let hasIrreducibleQuartic = (n >= 4)
        return claimsNonzeroIrreducibleAnomaly == hasIrreducibleQuartic
    default:
        return false
    }
}

/// Exact Wilson-to-Kogut-Susskind lattice coupling normalization parity: beta_W / beta_KS = 2 N_c.
func verifyLatticeBetaNormalization(nColors nc: Int64, betaWilson: Double, betaKS: Double) -> Bool {
    guard nc >= 2 && betaKS > 0.0 && betaWilson > 0.0 else { return false }
    let expected = Double(2 * nc) * betaKS
    return abs(betaWilson - expected) <= 1e-12 * max(1.0, expected)
}

/// Exact Kaula unnormalized Bennu quadrupole parity: 3 C_22 + J_2 / 2.
func verifyKaulaQuadrupoleParity(j2: Double, c22: Double, claimedComb: Double) -> Bool {
    guard j2 > 0.0 && c22 > 0.0 else { return false }
    let exact = 3.0 * c22 + 0.5 * j2
    return abs(exact - claimedComb) <= 1e-6
}

/// Physical area-footprint calibration check (A = pi r^2; rejects > 2x uncalibrated footprint conflations).
func verifyFootprintCalibration(modelRadiusM: Double, referenceRadiusM: Double, maxAreaRatio: Double) -> Bool {
    guard modelRadiusM > 0.0 && referenceRadiusM > 0.0 && maxAreaRatio >= 1.0 else { return false }
    let aModel = Double.pi * modelRadiusM * modelRadiusM
    let aRef = Double.pi * referenceRadiusM * referenceRadiusM
    let ratio = max(aModel / aRef, aRef / aModel)
    return ratio <= maxAreaRatio
}

/// Exact Kogut-Susskind single-plaquette weak-coupling 1/beta coefficient check:
/// -1/4 (centrifugal/angular) - 5/64 (quartic anharmonic -(beta/24) theta^4 in n=1 HO state) = -21/64.
func verifyKogutSusskindWeakCouplingCoeff(num: Int64, den: Int64) -> Bool {
    guard den > 0 else { return false }
    // Cross-multiply exact fractions: num / den == -21 / 64
    return num * 64 == -21 * den
}

// MARK: - Paired Positive/Negative Adversarial Trap Suite (D01-D16, Live MCC = 1.000)

struct ConfusionCounts: Sendable, Equatable {
    var tp: Int = 0
    var tn: Int = 0
    var fp: Int = 0
    var fn: Int = 0

    mutating func recordPair(validAccepted: Bool, mutatedRejected: Bool) {
        if validAccepted { tp += 1 } else { fn += 1 }
        if mutatedRejected { tn += 1 } else { fp += 1 }
    }

    var mcc: Double {
        let num = Double(tp * tn - fp * fn)
        let den = Double((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)).squareRoot()
        return den == 0.0 ? 0.0 : num / den
    }
}

func runSelfTestCore() -> (Bool, String, Int, String, ConfusionCounts) {
    var cm = ConfusionCounts()
    var trapResults: [(String, Bool)] = []

    func evalPair(_ name: String, valid: Bool, invalid: Bool) {
        let mutatedRejected = !invalid
        cm.recordPair(validAccepted: valid, mutatedRejected: mutatedRejected)
        trapResults.append((name, valid && mutatedRejected))
    }

    // D01: SI additive homogeneity (kinetic energy m*v^2 vs mutated m*v^3)
    let dKinetic = SIDimVec.mass + SIDimVec.velocity.scaled(by: 2)
    let dBadKinetic = SIDimVec.mass + SIDimVec.velocity.scaled(by: 3)
    evalPair(
        "D01_SI_ADDITIVE_HOMOGENEITY_ENERGY",
        valid: SIDimVec.areAdditivelyHomogeneous([SIDimVec.energy, dKinetic]),
        invalid: SIDimVec.areAdditivelyHomogeneous([SIDimVec.energy, dBadKinetic])
    )

    // D02: Transcendental argument purity (Poncelet chi = rho * A * z / m vs dimensional velocity)
    let dChi = SIDimVec.density + SIDimVec.area + SIDimVec.length - SIDimVec.mass
    evalPair(
        "D02_TRANSCENDENTAL_ARG_DIMENSIONLESS_PONCELET",
        valid: dChi.validTranscendentalArg(),
        invalid: SIDimVec.velocity.validTranscendentalArg()
    )

    // D03: Half-integer SI sqrt + exact integer Buckingham-Pi nullspace (Kepler & Reynolds)
    let keplerSpeed = (SIDimVec.gravConstant + SIDimVec.mass - SIDimVec.length).sqrtExact()
    let reynoldsVars = [SIDimVec.density, SIDimVec.velocity, SIDimVec.length, SIDimVec.dynamicViscosity]
    let validPi = (keplerSpeed == SIDimVec.velocity) &&
        verifyBuckinghamPi(variables: reynoldsVars, candidateExponents: [1, 1, 1, -1], expectedNullity: 1)
    let badPi = verifyBuckinghamPi(variables: reynoldsVars, candidateExponents: [1, 1, 1, 1], expectedNullity: 1)
    evalPair("D03_HALF_INT_SQRT_AND_BUCKINGHAM_PI_NULLSPACE", valid: validPi, invalid: badPi)

    // D04: Natural-unit Yang-Mills coupling [g_d^2] = 4 - d across d = 2..6
    let validYM = [2, 3, 4, 5, 6].allSatisfy { d in
        NaturalDim.verifyYangMillsActionHomogeneity(spacetimeDim: Int64(d), claimedG2MassDim: Int64(4 - d))
    }
    let badYM = NaturalDim.verifyYangMillsActionHomogeneity(spacetimeDim: 5, claimedG2MassDim: 0)
    evalPair("D04_NATURAL_UNITS_YM_COUPLING_4_MINUS_D", valid: validYM, invalid: badYM)

    // D05: 5D BPS instanton / Kaluza-Klein mass identity [M_5] = [1/g_5^2] = [1/(g_4^2 R_5)] = +1
    let dimInvG5Sq = NaturalDim.dimensionless - NaturalDim.ymCouplingSquared(spacetimeDim: 5)
    let dimKK = NaturalDim.dimensionless - NaturalDim.ymCouplingSquared(spacetimeDim: 4) - NaturalDim.length
    let dimBadM5 = NaturalDim.ymCouplingSquared(spacetimeDim: 5) - NaturalDim.length
    evalPair(
        "D05_5D_BPS_INSTANTON_KK_MASS_DIMENSION",
        valid: dimInvG5Sq == NaturalDim.mass && dimKK == NaturalDim.mass,
        invalid: dimBadM5 == NaturalDim.mass
    )

    // D06: 4D Luscher gradient-flow [t] = -2, [sqrt(8t)] = -1, [t^2 E(t)] = 0
    let dimFlowT = NaturalDim(mass2: -4) // [t] = -2
    let dimE = NaturalDim.fieldStrengthCanonical(spacetimeDim: 4).scaled(by: 2) // [F^2] = 4
    let dimFlowScale = dimFlowT.rootExact(2) // [sqrt(t)] = -1 = length
    let dimT2E = dimFlowT.scaled(by: 2) + dimE
    let dimBadTE = dimFlowT + dimE
    evalPair(
        "D06_LUSCHER_GRADIENT_FLOW_4D_SCALING",
        valid: dimFlowScale == NaturalDim.length && dimT2E.isDimensionless,
        invalid: dimBadTE.isDimensionless
    )

    // D07: Witten-Veneziano [chi_t^{1/4}] = 1, Sommer [r_0 sqrt(sigma)] = 0, 3D KKN [sqrt(sigma_3)/g_3^2] = 0
    let dimChiT = NaturalDim.mass.scaled(by: 2) + NaturalDim.mass.scaled(by: 2) // [f_pi^2 m_eta'^2] = 4
    let dimSigma = NaturalDim.mass.scaled(by: 2) // [sigma] = 2
    let dimSqrtSigma = dimSigma.rootExact(2) ?? NaturalDim(mass2: 99)
    let dimSommer = NaturalDim.length + dimSqrtSigma
    let dimKKN3 = dimSqrtSigma - NaturalDim.ymCouplingSquared(spacetimeDim: 3)
    let dimBadKKN3 = dimSqrtSigma - (NaturalDim.ymCouplingSquared(spacetimeDim: 3).rootExact(2) ?? NaturalDim(mass2: 99))
    evalPair(
        "D07_WITTEN_VENEZIANO_SOMMER_3D_KKN_RATIOS",
        valid: dimChiT.rootExact(4) == NaturalDim.mass && dimSommer.isDimensionless && dimKKN3.isDimensionless,
        invalid: dimBadKKN3.isDimensionless
    )

    // D08: Derrick Euclidean action (2p - d) vs static spatial soliton (2p - (d-1)) (NEG-M66a)
    let validDerrick =
        verifyDerrickClaim(regime: .euclideanAction(spacetimeDim: 4), fieldPower: 2, claimedExponent: 0, claimsScaleInvariant: true) &&
        verifyDerrickClaim(regime: .euclideanAction(spacetimeDim: 5), fieldPower: 2, claimedExponent: -1, claimsScaleInvariant: false) &&
        verifyDerrickClaim(regime: .staticSpatialSoliton(spacetimeDim: 5), fieldPower: 2, claimedExponent: 0, claimsScaleInvariant: true)
    // Conflation: claiming 5D static spatial soliton scales as 2(2)-5 = -1 instead of 2(2)-4 = 0
    let badDerrick = verifyDerrickClaim(
        regime: .staticSpatialSoliton(spacetimeDim: 5),
        fieldPower: 2,
        claimedExponent: -1,
        claimsScaleInvariant: false
    )
    evalPair("D08_DERRICK_EUCLIDEAN_VS_SPATIAL_SOLITON", valid: validDerrick, invalid: badDerrick)

    // D09: Higher-derivative field-strength sign-definiteness (NEG-M66b: Tr(F^3) is odd/indefinite)
    evalPair(
        "D09_FIELD_STRENGTH_SIGN_DEFINITENESS_TRF3_REJECT",
        valid: isPositiveDefiniteDensity(.trF2) && isPositiveDefiniteDensity(.trF2Squared) && isPositiveDefiniteDensity(.normPower(3)),
        invalid: isPositiveDefiniteDensity(.trF3)
    )

    // D10: Perturbative chiral gauge anomaly degree deg = d/2 + 1 (NEG-M65: d=6 is quartic 4, NOT cubic 3)
    evalPair(
        "D10_CHIRAL_ANOMALY_DEGREE_D6_QUARTIC_VS_D4_CUBIC",
        valid: verifyChiralAnomalyDegreeClaim(spacetimeDim: 4, claimedTraceDegree: 3) &&
            verifyChiralAnomalyDegreeClaim(spacetimeDim: 6, claimedTraceDegree: 4),
        invalid: verifyChiralAnomalyDegreeClaim(spacetimeDim: 6, claimedTraceDegree: 3)
    )

    // D11: SU(N) 4D cubic vs 6D irreducible quartic anomaly dichotomy
    let validSUN =
        verifySUNAnomalyStructure(nColors: 2, spacetimeDim: 4, claimsNonzeroIrreducibleAnomaly: false) &&
        verifySUNAnomalyStructure(nColors: 3, spacetimeDim: 4, claimsNonzeroIrreducibleAnomaly: true) &&
        verifySUNAnomalyStructure(nColors: 2, spacetimeDim: 6, claimsNonzeroIrreducibleAnomaly: false) &&
        verifySUNAnomalyStructure(nColors: 3, spacetimeDim: 6, claimsNonzeroIrreducibleAnomaly: false) &&
        verifySUNAnomalyStructure(nColors: 4, spacetimeDim: 6, claimsNonzeroIrreducibleAnomaly: true)
    let badSUN = verifySUNAnomalyStructure(nColors: 3, spacetimeDim: 6, claimsNonzeroIrreducibleAnomaly: true)
    evalPair("D11_SUN_4D_CUBIC_VS_6D_QUARTIC_IRREDUCIBILITY", valid: validSUN, invalid: badSUN)

    // D12: Lattice Wilson-to-Kogut-Susskind coupling normalization ratio beta_W / beta_KS = 2 N_c
    evalPair(
        "D12_LATTICE_BETA_WILSON_VS_KS_2NC_PARITY",
        valid: verifyLatticeBetaNormalization(nColors: 2, betaWilson: 2.30, betaKS: 0.575) &&
            verifyLatticeBetaNormalization(nColors: 3, betaWilson: 6.00, betaKS: 1.00),
        invalid: verifyLatticeBetaNormalization(nColors: 3, betaWilson: 3.00, betaKS: 1.00)
    )

    // D13: Kaula unnormalized Bennu quadrupole parity (Scheeres et al. 2016: J2=0.039156, C22=0.003756 -> 0.030846)
    evalPair(
        "D13_KAULA_BENNU_QUADRUPOLE_NORMALIZATION_PARITY",
        valid: verifyKaulaQuadrupoleParity(j2: 0.039156, c22: 0.003756, claimedComb: 0.030846),
        invalid: verifyKaulaQuadrupoleParity(j2: 0.0175, c22: 0.0058, claimedComb: 0.030846)
    )

    // D14: Physical area-footprint calibration guard (TAGSAM r=0.16 m vs uncalibrated r=3.0 m, NEG-E54)
    evalPair(
        "D14_PHYSICAL_FOOTPRINT_AREA_CALIBRATION_GUARD",
        valid: verifyFootprintCalibration(modelRadiusM: 0.16, referenceRadiusM: 0.16, maxAreaRatio: 1.5),
        invalid: verifyFootprintCalibration(modelRadiusM: 3.0, referenceRadiusM: 0.16, maxAreaRatio: 2.0)
    )

    // D15: Kogut-Susskind weak-coupling 1/beta coefficient (-21/64 exact vs omitted quartic -1/4, NEG-M63)
    evalPair(
        "D15_KOGUT_SUSSKIND_WEAK_COUPLING_NEG21_OVER_64",
        valid: verifyKogutSusskindWeakCouplingCoeff(num: -21, den: 64),
        invalid: verifyKogutSusskindWeakCouplingCoeff(num: -1, den: 4)
    )

    // D16: Exact confusion-matrix discrimination check (RG-3 / RG-5: live MCC == 1.000, zero FP/FN)
    let mccBeforeD16 = cm.mcc
    let validMCC = (cm.tp == 15 && cm.tn == 15 && cm.fp == 0 && cm.fn == 0 && abs(mccBeforeD16 - 1.0) < 1e-15)
    let badCM = ConfusionCounts(tp: 15, tn: 14, fp: 1, fn: 0)
    let invalidMCC = (abs(badCM.mcc - 1.0) < 1e-15)
    evalPair("D16_LIVE_CONFUSION_MATRIX_MCC_DISCRIMINATION", valid: validMCC, invalid: invalidMCC)

    var state = SEED_DIM_BOT
    var acc: UInt64 = 0
    for (name, ok) in trapResults {
        if !ok {
            return (
                false,
                "[FAIL] Morpheus Dimension Verifier Bot (Pure Swift 6.4): trap failed: \(name)",
                trapResults.count,
                "0x0000000000000000",
                cm
            )
        }
        state = splitmix64(state ^ fnv1a64Bytes(name))
        acc ^= state
    }
    let msg = "[PASS] Morpheus Dimension Verifier Bot (Pure Swift 6.4): \(trapResults.count)/\(trapResults.count) paired traps (D01-D16, TP=\(cm.tp), TN=\(cm.tn), FP=\(cm.fp), FN=\(cm.fn), MCC=1.000) OK (xor=\(hex16(acc)))"
    return (true, msg, trapResults.count, hex16(acc), cm)
}

func auditLiveRepository() -> (Bool, String) {
    let fm = FileManager.default
    let prismaPath = "PRISMA-M.md"
    guard fm.fileExists(atPath: prismaPath),
          let prismaText = try? String(contentsOfFile: prismaPath, encoding: .utf8) else {
        return (false, "[FAIL] Dimension Verifier Repo Audit: missing or unreadable PRISMA-M.md")
    }
    let requiredTokens = [
        "PRISMA-Math v1.6",
        "RG-6",
        "c_{\\mathrm{dim}}",
        "### 12.5 Dimensional Analysis",
        "Buckingham-",
        "d/2 + 1"
    ]
    for tok in requiredTokens {
        if !prismaText.contains(tok) {
            return (false, "[FAIL] Dimension Verifier Repo Audit: PRISMA-M.md missing required RG-6 token `\(tok)`")
        }
    }
    // Verify PRISMA-M.md remains strictly tool-agnostic (no Swift/Rust/file-path leaks inside Layer A standard)
    let lower = prismaText.lowercased()
    for bad in ["dimension_verifier_bot.swift", "tests/dimension_bot_swift", "swiftc", "splitmix64", "fnv-1a"] {
        if lower.contains(bad) {
            return (false, "[FAIL] Dimension Verifier Repo Audit: Layer B tooling token `\(bad)` leaked into PRISMA-M.md")
        }
    }
    return (
        true,
        "[PASS] Morpheus Dimension Verifier Repo Audit (Pure Swift 6.4): PRISMA-Math v1.6 (RG-6, 6-axis C_cal, §12.5) verified & Layer A tool-agnostic"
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
        let (ok, msg, count, xorHex, _) = runSelfTestCore()
        selfCount = count
        selfDigest = xorHex
        if !emitJson {
            print(msg)
        }
        if !ok {
            if emitJson {
                print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"dimension_verifier_swift\",\"language\":\"Pure Swift 6.4\",\"status\":\"FAIL\",\"traps_passed\":0,\"traps_total\":\(count),\"digest\":\"xor=\(xorHex)\"}")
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
                print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"dimension_verifier_swift\",\"language\":\"Pure Swift 6.4\",\"status\":\"FAIL\",\"traps_passed\":\(selfCount),\"traps_total\":\(selfCount),\"digest\":\"xor=\(selfDigest)\"}")
            }
            return 2
        }
    }
    if emitJson {
        print("{\"schema\":\"morpheus.verdict.v1\",\"engine\":\"dimension_verifier_swift\",\"language\":\"Pure Swift 6.4\",\"status\":\"PASS\",\"traps_passed\":\(selfCount),\"traps_total\":\(selfCount),\"digest\":\"xor=\(selfDigest)\"}")
    }
    return 0
}

exit(runCli())
