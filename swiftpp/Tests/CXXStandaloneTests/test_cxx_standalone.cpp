#include "ergentics_cxx.hpp"

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <string_view>
#include <vector>

using namespace ergentics;

namespace {

int g_failed = 0;

void expect(bool cond, std::string_view msg) {
    if (cond) {
        std::printf("  [PASS] %.*s\n", static_cast<int>(msg.size()), msg.data());
    } else {
        std::printf("  [FAIL] %.*s\n", static_cast<int>(msg.size()), msg.data());
        ++g_failed;
    }
}

} // namespace

int main() {
    std::printf("=== Lane 1: Standalone Pure C++20 SWE-Sweep ===\n");

    // 1. D-Type: Anti-cancellation summation & exact Mobius arithmetic.
    std::vector<double> cancel_seq = {1e16, 1.0, -1e16, 1.0, 1e16, 1.0, -1e16, 1.0};
    SummationSweepResult sw = run_summation_sweep(cancel_seq.data(), cancel_seq.size());
    expect(sw.all_finite && std::abs(sw.naive_forward - 4.0) > 1.0 && std::abs(sw.neumaier - 4.0) < 1e-12,
           "D-Type: catastrophic cancellation trapped in naive_forward and recovered by Neumaier");
    expect(mobius_mu(1) == 1 && mobius_mu(6) == 1 && mobius_mu(4) == 0 && mobius_mu(30) == -1,
           "D-Type: exact Mobius function values");

    // 2. D-Type: First-principles exact prime counts & winding up to m = 40 (no cached JSONs).
    WindingDistribution w6  = compute_exact_winding_distribution(6);
    WindingDistribution w8  = compute_exact_winding_distribution(8);
    WindingDistribution w16 = compute_exact_winding_distribution(16);
    WindingDistribution w40 = compute_exact_winding_distribution(40);
    expect(w6.total_primes == 32 && w8.total_primes == 78 && w16.total_primes == 8196,
           "D-Type: exact pi(6)=32, pi(8)=78, pi(16)=8196 from 72-edge transfer matrix");
    expect(w40.total_primes == 54975717792LL && w40.non_multiple_12_closed == 0,
           "D-Type: exact pi(40)=54,975,717,792 and 0 non-multiple-of-12 closed walks");
    expect(ihara_bass_residual(0.137) < 1e-10 && ihara_bass_residual(0.29) < 1e-10,
           "D-Type: Ihara-Bass determinant identity at multiple u values");

    // 3. D-Type: Tune theorem (Lemma 4.1, Theorem 4.2, negative control NEG-M4) up to m=12.
    TuneCheckReport tune = verify_tune_theorem(12);
    expect(tune.lemma_l1 && tune.lemma_l2 && tune.lemma_l3 && tune.backtrack_counterexample_confirmed,
           "D-Type: Lemmas L1/L2/L3 and NEG-M4 backtracking counterexample confirmed");
    expect(tune.rooted_primes_checked > 0 && tune.decode_failures == 0 && tune.periodic_tune_failures == 0,
           "D-Type: local tune decoder 0 failures across all rooted primes up to m=12");

    // 4. R-Type: Global matrix invariants, off-diagonal spike rejection, NaN poisoning, conservation.
    double gram[4], cov[4];
    build_tonnetz_gram(gram);
    build_tonnetz_covariance_per_step(cov);
    MatrixInvariantReport g_rep = check_symmetric_pd(gram, 2, 1e-12, 1e-12);
    MatrixInvariantReport c_rep = check_symmetric_pd(cov, 2, 1e-12, 1e-12);
    expect(g_rep.code == INV_OK && c_rep.code == INV_OK && c_rep.lambda_min > 0.02,
           "R-Type: Tonnetz Gram G and Cov=(1/2)G^-1 globally PD (Cholesky + Jacobi)");

    double spiked[4] = {1.0, 2.5, 2.5, 1.0}; // positive diagonals, indefinite global matrix!
    MatrixInvariantReport sp_rep = check_symmetric_pd(spiked, 2, 1e-12, 1e-12);
    expect(sp_rep.diagonal_positive && !sp_rep.cholesky_ok && sp_rep.lambda_min < 0.0 &&
           sp_rep.code == INV_NOT_POSITIVE_DEFINITE,
           "R-Type: off-diagonal spike rejected globally despite diag(P) > 0");

    double poisoned[4] = {1.0, std::nan(""), 0.0, 1.0};
    expect(check_symmetric_pd(poisoned, 2, 1e-12, 1e-12).code == INV_NON_FINITE,
           "R-Type: NaN poisoning rejected immediately");

    double lap[576];
    build_laplacian_matrix(lap);
    MatrixInvariantReport l_rep = check_symmetric_psd_nullity(lap, 24, 1, 1e-12, 1e-9);
    expect(l_rep.code == INV_OK && l_rep.zero_eigenvalue_count == 1,
           "R-Type: Laplacian 3I - A is globally PSD with exact nullity 1");

    double twisted[2 * 576];
    build_twisted_adjacency_complex(1.2345, twisted);
    double herm_err = 0.0;
    expect(check_hermitian_complex(twisted, 24, 1e-12, &herm_err),
           "R-Type: twisted adjacency A_phi is globally Hermitian");

    ExactConservationReport cons40 = check_exact_integer_conservation(w40.prime_counts, 17, w40.total_primes);
    expect(cons40.code == INV_OK, "R-Type: exact integer conservation sum_w pi(40,w) == pi(40)");

    // 5. P-Type: Rung-1 distributional calibration & Correspondence error decay (m=12 -> m=40).
    auto cal_for_dist = [](const WindingDistribution& wd) {
        double p[17];
        for (int i = 0; i < 17; ++i) p[i] = static_cast<double>(wd.prime_counts[i]) / static_cast<double>(wd.total_primes);
        return evaluate_discrete_gaussian_calibration(p, 17, wd.w_min, static_cast<double>(wd.length_m) / 24.0);
    };
    Rung1CalibrationReport cal12 = cal_for_dist(compute_exact_winding_distribution(12));
    Rung1CalibrationReport cal24 = cal_for_dist(compute_exact_winding_distribution(24));
    Rung1CalibrationReport cal40 = cal_for_dist(w40);
    expect(cal40.code == INV_OK && cal40.total_variation < cal24.total_variation &&
           cal24.total_variation < cal12.total_variation && cal40.total_variation < 0.02,
           "P-Type: Rung-1 TV distance decays monotonically m=12 -> 24 -> 40");
    expect(std::abs(cal12.skewness) < 1e-12 && std::abs(cal24.skewness) < 1e-12 && std::abs(cal40.skewness) < 1e-12 &&
           std::abs(cal40.excess_kurtosis) < std::abs(cal24.excess_kurtosis) &&
           std::abs(cal24.excess_kurtosis) < std::abs(cal12.excess_kurtosis) &&
           40.0 * std::abs(cal40.excess_kurtosis) < 10.0 &&
           std::abs(cal40.variance - 40.0 / 24.0) < 1e-3,
           "P-Type: Rung-1 Edgeworth O(1/m) excess-kurtosis decay, zero skewness, & variance correspondence C-2");

    // 6. Correspondence C-1/C-3 & EDO threshold (NEG-M2, NEG-M3).
    FluxWindowReport fw = evaluate_flux_window();
    expect(fw.cyclic_ramanujan[1] && fw.cyclic_ramanujan[2] && !fw.cyclic_ramanujan[3] && !fw.cyclic_ramanujan[12] &&
           fw.min_eig_at_2pi_3 < 1e-12,
           "Correspondence C-3 / NEG-M2: cyclic winding covers Ramanujan iff n<=2 & Dirac point at 2pi/3");

    EDOComparisonReport edo = evaluate_edo_ramanujan_comparison();
    expect(edo.ramanujan_12 && edo.ramanujan_31 && !edo.ramanujan_53,
           "Correspondence / NEG-M3: 12-EDO & 31-EDO Ramanujan; 53-EDO fails graph RH");

    // 7. RCT-1 (signing census), RCT-2 (keyed 2-adic slope), & RCT-3 (keyed MC non-backtracking walk null).
    SigningCensusReport sc = run_signing_census_exact();
    expect(sc.passed && sc.voice_parity_rank == 7372,
           "RCT-1 / NEG-M9: exact 8192 signing census (7675 Ramanujan, voice-parity rank 7372)");

    PRNGKey k_treat{fnv1a_64_cstr("prime-cadences"), fnv1a_64_cstr("RCT-2-treat"), 0, 20261125ULL};
    PRNGKey k_ctrl{fnv1a_64_cstr("prime-cadences"), fnv1a_64_cstr("RCT-2-ctrl"), 0, 20261125ULL};
    TwoAdicRCTReport rct2 = run_two_adic_slope_rct(k_treat, k_ctrl, 2000);
    expect(rct2.passed, "RCT-2 / NEG-M10: 2-adic slope 2 on fixed discs vs slope 1 on non-fixed controls");

    PRNGKey k_rct3{fnv1a_64_cstr("prime-cadences"), fnv1a_64_cstr("RCT-3-winding-null"), 0, 20261125ULL};
    WindingNullRCTReport rct3 = run_winding_null_rct(12, k_rct3, 100000);
    expect(rct3.passed && rct3.non_multiple_12_observed == 0 && rct3.exact_closed_vs_prime_tv > 0.0,
           "RCT-3: keyed MC closed walks match exact N_12(w)/N_12 null & isolate Mobius primitivity correction");

    // 8. Seam (D <-> R <-> P): bit-exact keyed PRNG & guarded P->R->D boundary.
    KeyedPRNG r1 = KeyedPRNG::from_key(k_treat);
    KeyedPRNG r2 = KeyedPRNG::from_key(k_treat);
    bool replay_ok = true;
    for (int i = 0; i < 64; ++i) {
        if (r1.next_u64() != r2.next_u64()) replay_ok = false;
    }
    expect(replay_ok, "Seam (D <-> P): keyed PRNG bit-exact replay");

    SeamPolicy pol{0.05, 0.25, 1e-6, 0.0, 6.283185307179586};
    SeamDecision ok_dec = guarded_flux_kernel_handoff(cal40, cov, 3.141592653589793, pol);
    SeamDecision bad_cov = guarded_flux_kernel_handoff(cal40, spiked, 3.141592653589793, pol);
    SeamDecision bad_ood = guarded_flux_kernel_handoff(cal40, cov, -1.0, pol);
    SeamDecision bad_kurt = guarded_flux_kernel_handoff(cal12, cov, 3.141592653589793, pol);
    Rung1CalibrationReport bad_cal = cal40;
    bad_cal.total_variation = 0.40;
    SeamDecision bad_tv = guarded_flux_kernel_handoff(bad_cal, cov, 3.141592653589793, pol);
    expect(ok_dec.allowed && ok_dec.code == SEAM_OK &&
           !bad_cov.allowed && bad_cov.code == SEAM_REJECT_INDEFINITE_COV &&
           !bad_ood.allowed && bad_ood.code == SEAM_REJECT_OOD_FLUX &&
           !bad_kurt.allowed && bad_kurt.code == SEAM_REJECT_UNCALIBRATED_KURTOSIS &&
           !bad_tv.allowed && bad_tv.code == SEAM_REJECT_UNCALIBRATED_TV,
           "Seam (P -> R -> D): guarded handoff allows calibrated PD m=40 and blocks indefinite/OOD/kurtosis/TV violations");

    // 9. ADPIE Cycle 2B: Section 7 & Eisenstein exact verifiers.
    SandpileSNFReport snf = compute_sandpile_group_snf();
    expect(snf.passed && snf.group_order == 156008448LL,
           "Thm 7.7: exact 23x23 Smith Normal Form K(X) = Z/2+Z/2+Z/8+Z/736+Z/6624 (|K|=156,008,448)");

    GonalityAutReport gon = verify_gonality_and_automorphisms();
    expect(gon.passed && gon.aut_order == 24 && gon.involution_count == 13 &&
           gon.tree_quotient_count == 0 && gon.computed_gonality == 6,
           "Prop 7.2 & Thm 7.8 / NEG-M7: |Aut(X)|=24, 13 involutions (0 tree quotients), Dhar gon(X)=6");

    F2CurvesReport f2 = verify_f2_curves_and_weil();
    expect(f2.passed && f2.p44_point_counts[5] == 27 && f2.cofactor_a0_deg4_places == -1,
           "Thm 3.5 & Props 7.9-7.10 / NEG-M5/M6: P_44 N_6=27<N_2=39, a=0 place=-1, & F_{2^k} counts on A,B (k<=5)");

    Eisenstein12MapsReport eis = verify_eisenstein_12_maps();
    expect(eis.passed,
           "Prop 3.7 / NEG-M1: all 12 Tonnetz-axis maps Z[omega]->Z_12 have multiplier conductor 12 (0 ideals)");

    SchottkyGroupReport sch = verify_schottky_group();
    expect(sch.passed && sch.bt_ball_r7_distinct == 382 && sch.gamma0_tr == 85 && sch.gamma0_det == 256,
           "Thms 7.1 & 7.13 / NEG-M8: 13 hyperbolic Schreier gens, 382 distinct BT r<=7 vertices, tau(g0)=7225/256>4");

    // 10. ADPIE Cycle 4: Original Novelty Theorems (Theorems A, B, C & NEG-M11).
    NoveltyTuneClassificationReport nov_tune = verify_novelty_tune_classification(32);
    expect(nov_tune.passed && nov_tune.max_link_intersection == 2 &&
           nov_tune.t_orbit_failures == 0 && nov_tune.ti_octatonic_failures == 4 &&
           nov_tune.ti_unexpected_failures == 0 && nov_tune.neg_m11_verified,
           "Novelty 1 (Thms A & B / NEG-M11): N<=32 max|L0∩Lt|=2, 0 T-fails, exact 4 octatonic T/I fails, NEG-M11 verified");

    EdgeworthWindingReport edge40 = evaluate_edgeworth_winding_calibration(40);
    expect(edge40.passed && edge40.tv_gain_4 > 10.0 && edge40.tv_gain_6 > 70.0 &&
           std::fabs(edge40.m_times_excess_kurtosis - (-8.5)) < 0.01,
           "Novelty 2 (Thm C / C-2' & C-2''): m=40 m*k4=-8.495 vs -17/2, Edgeworth TV gains >10x (4th) and >70x (6th)");

    TonnetzAxisCumulantReport ax40 = verify_tonnetz_axis_cumulants(40);
    expect(ax40.passed && ax40.bad_divisibility_count == 0 && ax40.max_isotropy_spread_4th < 0.02,
           "Novelty 2 (Thm C 2D Isotropy): m=40 exact coboundaries & universal -17/(2m) kurtosis across W=-u, v, 4u+3v");

    // 11. ADPIE Cycle 5: Theorem D (Three-Pincer Hilbert Class Field Obstruction), NEG-E10 & Section 7 completion.
    TheoremDPincerReport thm_d = verify_theorem_d_pincer();
    expect(thm_d.passed && thm_d.deg9_to_14_survivors == 0 && thm_d.deg7_max_surviving_u == 4 &&
           thm_d.deg8_max_surviving_u == 4 && thm_d.deg6_max_surviving_u == 8 && thm_d.deg6_u16_h1_dead == 1,
           "Novelty 3 (Thm D): n=9..14 & n>=15 killed unconditionally (n<=8), n=7,8 h_F=1 u<=4, n=6 u<=8 (d_F<=2.65e7)");

    ShimuraGenus13Report shim13 = verify_shimura_genus13_census();
    expect(shim13.passed && shim13.total_pairs == 19 && shim13.torsion_free_pairs == 11 &&
           shim13.neg_e10_detected == 1 && shim13.gamma_h_count == 4,
           "Thm 7.11 / NEG-E10: exact 19 genus-13 pairs (11 torsion-free), caught omitted X_0^690(1) (phi=176, e3=8), 4 Gamma_H");

    Section7ArithmeticCycle5Report ar5 = verify_section7_arithmetic_cycle5();
    expect(ar5.passed && ar5.quad_hplus1_solutions == 3 && ar5.pgl2_f8_order == 504 &&
           ar5.pgl2_f8_order3_free_count == 56 && ar5.gamma0_powers_obstructed == 12,
           "Props 7.3, 7.17(b), 7.18(a): Siegel D<=1200 h+=1 -> {41x2, 137x1}, |PGL2(F8)|=504 (56/56 ord3 free), g0^k obstructed");

    // 12. Deterministic Keyed-PRNG (SplitMix64) C++20 Adversarial Fuzz & Boundary SWE-Sweep (2,500 trials).
    uint64_t fuzz_state = 0x4D4F525048455553ULL;
    auto fuzz_unit = [&]() -> double {
        constexpr double inv_2_53 = 1.0 / 9007199254740992.0;
        return static_cast<double>(splitmix64_next(fuzz_state) >> 11) * inv_2_53;
    };
    auto fuzz_signed = [&]() -> double {
        return 2.0 * fuzz_unit() - 1.0;
    };

    // 12a. Null, zero-length, subnormal, NaN, and +-Inf boundary rejections.
    bool boundary_ok = true;
    SummationSweepResult sw_empty = run_summation_sweep(nullptr, 0);
    if (!sw_empty.all_finite || sw_empty.neumaier != 0.0) boundary_ok = false;
    const double qnan = std::numeric_limits<double>::quiet_NaN();
    const double pinf = std::numeric_limits<double>::infinity();
    const double ninf = -std::numeric_limits<double>::infinity();
    const double subn = std::numeric_limits<double>::denorm_min();
    const double nan_buf[3] = {1.0, qnan, -1.0};
    const double inf_buf[3] = {1.0, pinf, ninf};
    const double sub_buf[3] = {subn, -subn, subn};
    if (all_finite_f64(nan_buf, 3) || all_finite_f64(inf_buf, 3) || !all_finite_f64(sub_buf, 3)) {
        boundary_ok = false;
    }
    if (run_summation_sweep(nan_buf, 3).all_finite || run_summation_sweep(inf_buf, 3).all_finite) {
        boundary_ok = false;
    }
    if (check_symmetric_pd(nullptr, 0, 1e-12, 1e-12).code != INV_EMPTY_INPUT) boundary_ok = false;
    if (check_symmetric_psd_nullity(nullptr, 0, 0, 1e-12, 1e-9).code != INV_EMPTY_INPUT) boundary_ok = false;
    double herm_err_fuzz = 0.0;
    if (check_hermitian_complex(nullptr, 0, 1e-12, &herm_err_fuzz) || !std::isnan(herm_err_fuzz)) {
        boundary_ok = false;
    }
    if (check_probability_simplex(nullptr, 0, 1e-12).code != INV_EMPTY_INPUT) boundary_ok = false;
    if (check_exact_integer_conservation(nullptr, 0, 0).code != INV_EMPTY_INPUT) boundary_ok = false;
    const int64_t int_neg[2] = {5, -1};
    if (check_exact_integer_conservation(int_neg, 2, 4).code != INV_NEGATIVE_PROBABILITY) boundary_ok = false;
    const double inf_mat[4] = {1.0, pinf, pinf, 1.0};
    if (check_symmetric_pd(inf_mat, 2, 1e-12, 1e-12).code != INV_NON_FINITE) boundary_ok = false;
    if (evaluate_discrete_gaussian_calibration(nullptr, 0, -2, 1.0).code != INV_EMPTY_INPUT) boundary_ok = false;
    if (evaluate_discrete_gaussian_calibration(sub_buf, 3, -1, 0.0).code != INV_OUT_OF_DOMAIN) boundary_ok = false;
    if (evaluate_discrete_gaussian_calibration(sub_buf, 3, -1, -1.0).code != INV_OUT_OF_DOMAIN) boundary_ok = false;
    expect(boundary_ok, "CI-16 Fuzz 12a: null/empty/NaN/+-Inf/subnormal/overflow-free boundaries return safe rejections");

    // 12b. Arithmetic & PLR involution fuzz (1,000 trials).
    bool arith_fuzz_ok = true;
    const int64_t max_safe_i64 = std::numeric_limits<int64_t>::max();
    if (gcd_i64(0, 0) != 0 || gcd_i64(max_safe_i64, 1) != 1 || gcd_i64(max_safe_i64, max_safe_i64) != max_safe_i64) {
        arith_fuzz_ok = false;
    }
    if (mobius_mu(0) != 0 || mobius_mu(-12) != 0 || mobius_mu(std::numeric_limits<int32_t>::min()) != 0) {
        arith_fuzz_ok = false;
    }
    for (int trial = 0; trial < 1000; ++trial) {
        const uint64_t r_a = splitmix64_next(fuzz_state);
        const uint64_t r_b = splitmix64_next(fuzz_state);
        const int64_t a_val = static_cast<int64_t>(r_a % 2000000001ULL) - 1000000000LL;
        const int64_t b_val = static_cast<int64_t>(r_b % 2000000001ULL) - 1000000000LL;
        const int64_t g_val = gcd_i64(a_val, b_val);
        if (g_val < 0 || (g_val > 0 && ((a_val % g_val) != 0 || (b_val % g_val) != 0))) {
            arith_fuzz_ok = false;
        }
        const int32_t n_val = static_cast<int32_t>(splitmix64_next(fuzz_state) % 100000ULL) + 1;
        const int32_t mu_v = mobius_mu(n_val);
        if (mu_v < -1 || mu_v > 1) arith_fuzz_ok = false;
        const int32_t vtx = static_cast<int32_t>(splitmix64_next(fuzz_state) % 24ULL);
        const int32_t mv_id = static_cast<int32_t>(splitmix64_next(fuzz_state) % 3ULL);
        const TriadMoveResult fwd = apply_plr_move(vtx, mv_id);
        const TriadMoveResult back = apply_plr_move(fwd.target_vertex, mv_id);
        if (fwd.target_vertex < 0 || fwd.target_vertex >= 24 || back.target_vertex != vtx ||
            fwd.voice_step + back.voice_step != 0 ||
            fwd.arriving_pitch != back.departing_pitch || fwd.departing_pitch != back.arriving_pitch) {
            arith_fuzz_ok = false;
        }
    }
    expect(arith_fuzz_ok, "CI-16 Fuzz 12b: 1,000-trial gcd/Mobius/PLR involution fuzz passes with exact reversibility");

    // 12c. Randomized Matrix & Simplex invariant fuzz (1,000 trials).
    bool matrix_fuzz_ok = true;
    for (int trial = 0; trial < 1000; ++trial) {
        const std::size_t n = static_cast<std::size_t>(splitmix64_next(fuzz_state) % 5ULL) + 1ULL;
        std::vector<double> basis(n * n, 0.0);
        std::vector<double> mat(n * n, 0.0);
        for (std::size_t i = 0; i < n * n; ++i) basis[i] = fuzz_signed();
        for (std::size_t i = 0; i < n; ++i) {
            for (std::size_t j = 0; j < n; ++j) {
                double dot = 0.0;
                for (std::size_t kk = 0; kk < n; ++kk) dot += basis[kk * n + i] * basis[kk * n + j];
                mat[i * n + j] = dot + ((i == j) ? 0.25 : 0.0);
            }
        }
        const MatrixInvariantReport pd_ok = check_symmetric_pd(mat.data(), n, 1e-11, 1e-11);
        if (pd_ok.code != INV_OK || !pd_ok.cholesky_ok || pd_ok.lambda_min <= 0.0) {
            matrix_fuzz_ok = false;
        }
        if (n >= 2) {
            std::vector<double> asym = mat;
            asym.at(1) += 1e-4;
            if (check_symmetric_pd(asym.data(), n, 1e-11, 1e-11).code != INV_NOT_SYMMETRIC) {
                matrix_fuzz_ok = false;
            }
        }
        std::vector<double> herm(2 * n * n, 0.0);
        for (std::size_t i = 0; i < n; ++i) {
            herm[2 * (i * n + i)] = fuzz_signed();
            for (std::size_t j = i + 1; j < n; ++j) {
                const double re = fuzz_signed();
                const double im = fuzz_signed();
                herm[2 * (i * n + j)] = re;
                herm[2 * (i * n + j) + 1] = im;
                herm[2 * (j * n + i)] = re;
                herm[2 * (j * n + i) + 1] = -im;
            }
        }
        if (!check_hermitian_complex(herm.data(), n, 1e-12, &herm_err_fuzz) || herm_err_fuzz > 1e-12) {
            matrix_fuzz_ok = false;
        }
        herm.at(1) = 0.05; // nonzero imaginary diagonal breaks Hermitian invariant
        if (check_hermitian_complex(herm.data(), n, 1e-12, &herm_err_fuzz)) {
            matrix_fuzz_ok = false;
        }

        std::vector<double> probs(n, 0.0);
        double psum = 0.0;
        for (std::size_t i = 0; i < n; ++i) {
            probs[i] = 0.01 + fuzz_unit();
            psum += probs[i];
        }
        for (std::size_t i = 0; i < n; ++i) probs[i] /= psum;
        if (check_probability_simplex(probs.data(), n, 1e-12).code != INV_OK) {
            matrix_fuzz_ok = false;
        }
        probs[0] = -probs[0] - 1e-3;
        if (check_probability_simplex(probs.data(), n, 1e-12).code != INV_NEGATIVE_PROBABILITY) {
            matrix_fuzz_ok = false;
        }
    }
    expect(matrix_fuzz_ok, "CI-16 Fuzz 12c: 1,000-trial random PD/asymmetric/Hermitian/simplex invariant sweep");

    // 12d. Correspondence, Calibration, & Guarded Flux Kernel Handoff fuzz (500 trials).
    bool seam_fuzz_ok = true;
    for (int trial = 0; trial < 500; ++trial) {
        const double dv = fuzz_signed() * 10.0;
        const double ov = fuzz_signed() * 10.0;
        const double rp = 0.01 + fuzz_unit();
        const CorrespondenceCheck neg_bnd = evaluate_correspondence(dv, ov, rp, -0.5);
        const CorrespondenceCheck inf_chk = evaluate_correspondence(dv, qnan, rp, 1.0);
        const CorrespondenceCheck ok_chk = evaluate_correspondence(dv, ov, rp, std::abs(dv - ov) + 1e-9);
        if (neg_bnd.finite || neg_bnd.within_bound || inf_chk.finite || !ok_chk.finite || !ok_chk.within_bound) {
            seam_fuzz_ok = false;
        }
        const double bad_flux = (trial % 2 == 0) ? -0.1 - fuzz_unit() : 6.4 + fuzz_unit();
        const SeamDecision bad_fdec = guarded_flux_kernel_handoff(cal40, cov, bad_flux, pol);
        if (bad_fdec.allowed || bad_fdec.code != SEAM_REJECT_OOD_FLUX || bad_fdec.deterministic_output != 0.0) {
            seam_fuzz_ok = false;
        }
        const SeamDecision nan_fdec = guarded_flux_kernel_handoff(cal40, cov, (trial % 2 == 0) ? qnan : pinf, pol);
        if (nan_fdec.allowed || nan_fdec.code != SEAM_REJECT_NON_FINITE) {
            seam_fuzz_ok = false;
        }
        const double phi_in = pol.flux_min + fuzz_unit() * (pol.flux_max - pol.flux_min);
        const SeamDecision ok_fdec = guarded_flux_kernel_handoff(cal40, cov, phi_in, pol);
        if (!ok_fdec.allowed || ok_fdec.code != SEAM_OK || !std::isfinite(ok_fdec.deterministic_output)) {
            seam_fuzz_ok = false;
        }
    }
    expect(seam_fuzz_ok, "CI-16 Fuzz 12d: 500-trial Correspondence & P->R->D Seam OOD/NaN fuzz sweep");

    // 12e. Adversarial FFI Crash-Ceiling, size_t Wraparound, Bounded C-String & INT64_MIN UB Controls.
    const std::size_t wrap_dim = (std::size_t{1} << 32) + 1U;
    double dummy_mat[4] = {1.0, 0.0, 0.0, 1.0};
    double dummy_err = 0.0;
    const MatrixInvariantReport pd_wrap = check_symmetric_pd(dummy_mat, wrap_dim, 1e-12, 1e-12);
    const MatrixInvariantReport pd_cap = check_symmetric_pd(dummy_mat, MAX_FFI_MATRIX_DIM + 1U, 1e-12, 1e-12);
    const MatrixInvariantReport psd_wrap = check_symmetric_psd_nullity(dummy_mat, wrap_dim, 0, 1e-12, 1e-9);
    const bool herm_wrap = check_hermitian_complex(dummy_mat, wrap_dim, 1e-12, &dummy_err);
    const ConservationReport simp_cap = check_probability_simplex(dummy_mat, MAX_FFI_ELEMS + 1U, 1e-12);
    const int64_t dummy_counts[2] = {1, 2};
    const ExactConservationReport cons_cap = check_exact_integer_conservation(dummy_counts, MAX_FFI_ELEMS + 1U, 3);
    const Rung1CalibrationReport cal_cap = evaluate_discrete_gaussian_calibration(dummy_mat, MAX_FFI_ELEMS + 1U, 0, 1.0);
    const SummationSweepResult sum_cap = run_summation_sweep(dummy_mat, MAX_FFI_ELEMS + 1U);
    const bool fin_cap = all_finite_f64(dummy_mat, MAX_FFI_ELEMS + 1U);
    const uint64_t cstr_null = fnv1a_64_cstr(nullptr);
    const uint64_t bytes_cap = fnv1a_64_bytes(nullptr, MAX_FFI_ELEMS + 1U);
    const int64_t gcd_min = gcd_i64(std::numeric_limits<int64_t>::min(), 4);
    const int64_t gcd_min2 = gcd_i64(std::numeric_limits<int64_t>::min(), std::numeric_limits<int64_t>::min());
    const bool ffi_ceilings_ok =
        (pd_wrap.code == INV_OUT_OF_DOMAIN) &&
        (pd_cap.code == INV_OUT_OF_DOMAIN) &&
        (psd_wrap.code == INV_OUT_OF_DOMAIN) &&
        (!herm_wrap && std::isnan(dummy_err)) &&
        (simp_cap.code == INV_OUT_OF_DOMAIN) &&
        (cons_cap.code == INV_OUT_OF_DOMAIN) &&
        (cal_cap.code == INV_OUT_OF_DOMAIN) &&
        (!sum_cap.all_finite) &&
        (!fin_cap) &&
        (cstr_null == fnv1a_64_view(std::string_view{})) &&
        (bytes_cap == fnv1a_64_bytes(std::span<const uint8_t>{})) &&
        (gcd_min == 4) &&
        (gcd_min2 == std::numeric_limits<int64_t>::max());
    expect(ffi_ceilings_ok, "CI-16 Fuzz 12e: L1 FFI crash ceilings (size_t wrap, dim/len caps, null/bounded cstr, INT64_MIN UB-free)");

    std::printf("=== Lane 1 C++20 Result: %s ===\n", g_failed == 0 ? "ALL PASS" : "FAILURES");
    return g_failed == 0 ? 0 : 1;
}

