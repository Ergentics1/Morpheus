#pragma once
// Quarantined L1_Sanitized C-ABI / Swift Lane-3 Pointer Shim Header (MIT OR Apache-2.0)
//
// Morpheus CI-16 Pointer-Origin Quarantine Policy:
//   - All core C++20 headers and `.cpp` implementations in ErgenticsCXX operate strictly on
//     bounds-checked `std::span`, `std::array`, `std::string_view`, and value references.
//   - Raw pointer C-ABI entrypoints required solely for Swift 6.4 <-> C++20 Lane-3 interop
//     (`withUnsafeBufferPointer`) and legacy C-ABI fuzz boundaries are strictly isolated to
//     this single audited header, where every raw pointer is null-checked and lifted immediately
//     into a bounded `std::span` / `std::string_view` before entering core logic.

#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <string_view>

#include "calibration.hpp"
#include "deterministic.hpp"
#include "invariants.hpp"
#include "keyed_prng.hpp"
#include "seam.hpp"
#include "tonnetz.hpp"

namespace ergentics {

// Hard L1_Sanitized FFI ceilings: prevent size_t multiplication wraparound, unbounded strlen
// segfaults, OOM allocation crashes, and C++ exception unwinding across C/Swift ABI boundaries.
inline constexpr std::size_t MAX_FFI_ELEMS = 1048576U;
inline constexpr std::size_t MAX_FFI_MATRIX_DIM = 1024U;
inline constexpr std::size_t MAX_FFI_CSTR_BYTES = 65536U;

inline uint64_t fnv1a_64_bytes(const uint8_t* data, std::size_t len) noexcept {
    if (!data || len == 0 || len > MAX_FFI_ELEMS) {
        return fnv1a_64_bytes(std::span<const uint8_t>{});
    }
    return fnv1a_64_bytes(std::span<const uint8_t>(data, len));
}

inline uint64_t fnv1a_64_cstr(const char* s) noexcept {
    if (!s) return fnv1a_64_view(std::string_view{});
    std::size_t len = 0;
    while (len < MAX_FFI_CSTR_BYTES && s[len] != '\0') {
        ++len;
    }
    return fnv1a_64_view(std::string_view(s, len));
}

inline uint64_t cxx_prng_next_u64(KeyedPRNG* rng) noexcept { return rng ? rng->next_u64() : 0ULL; }
inline double cxx_prng_next_unit(KeyedPRNG* rng) noexcept { return rng ? rng->next_unit_f64() : 0.0; }
inline uint64_t cxx_prng_next_bounded(KeyedPRNG* rng, uint64_t bound) noexcept {
    return rng ? rng->next_bounded(bound) : 0ULL;
}
inline double cxx_prng_next_normal(KeyedPRNG* rng) noexcept { return rng ? rng->next_normal_f64() : 0.0; }

inline double sum_naive_forward(const double* xs, std::size_t n) noexcept {
    if (!xs || n == 0 || n > MAX_FFI_ELEMS) return 0.0;
    return sum_naive_forward(std::span<const double>(xs, n));
}

inline double sum_naive_reverse(const double* xs, std::size_t n) noexcept {
    if (!xs || n == 0 || n > MAX_FFI_ELEMS) return 0.0;
    return sum_naive_reverse(std::span<const double>(xs, n));
}

inline double sum_kahan(const double* xs, std::size_t n) noexcept {
    if (!xs || n == 0 || n > MAX_FFI_ELEMS) return 0.0;
    return sum_kahan(std::span<const double>(xs, n));
}

inline double sum_neumaier(const double* xs, std::size_t n) noexcept {
    if (!xs || n == 0 || n > MAX_FFI_ELEMS) return 0.0;
    return sum_neumaier(std::span<const double>(xs, n));
}

inline SummationSweepResult run_summation_sweep(const double* xs, std::size_t n) noexcept {
    if ((!xs && n > 0) || n > MAX_FFI_ELEMS) {
        SummationSweepResult res{};
        res.all_finite = false;
        return res;
    }
    return run_summation_sweep(xs ? std::span<const double>(xs, n) : std::span<const double>{});
}

inline bool all_finite_f64(const double* xs, std::size_t n) noexcept {
    if ((!xs && n > 0) || n > MAX_FFI_ELEMS) return false;
    return all_finite_f64(xs ? std::span<const double>(xs, n) : std::span<const double>{});
}

inline MatrixInvariantReport check_symmetric_pd(
    const double* a_row_major, std::size_t n, double sym_tol, double pd_tol
) noexcept {
    if (!a_row_major || n == 0) {
        MatrixInvariantReport rep{};
        rep.code = INV_EMPTY_INPUT;
        return rep;
    }
    if (n > MAX_FFI_MATRIX_DIM) {
        MatrixInvariantReport rep{};
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
    try {
        return check_symmetric_pd(std::span<const double>(a_row_major, n * n), n, sym_tol, pd_tol);
    } catch (...) {
        MatrixInvariantReport rep{};
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
}

inline MatrixInvariantReport check_symmetric_psd_nullity(
    const double* a_row_major, std::size_t n, int32_t expected_nullity, double sym_tol, double zero_tol
) noexcept {
    if (!a_row_major || n == 0) {
        MatrixInvariantReport rep{};
        rep.code = INV_EMPTY_INPUT;
        return rep;
    }
    if (n > MAX_FFI_MATRIX_DIM) {
        MatrixInvariantReport rep{};
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
    try {
        return check_symmetric_psd_nullity(
            std::span<const double>(a_row_major, n * n), n, expected_nullity, sym_tol, zero_tol
        );
    } catch (...) {
        MatrixInvariantReport rep{};
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
}

inline bool check_hermitian_complex(
    const double* interleaved, std::size_t n, double tol, double* out_max_err
) noexcept {
    double err_val = std::numeric_limits<double>::quiet_NaN();
    if (!interleaved || n == 0 || n > MAX_FFI_MATRIX_DIM) {
        if (out_max_err) *out_max_err = err_val;
        return false;
    }
    const bool ok = check_hermitian_complex(std::span<const double>(interleaved, 2 * n * n), n, tol, err_val);
    if (out_max_err) *out_max_err = err_val;
    return ok;
}

inline ConservationReport check_probability_simplex(const double* probs, std::size_t n, double sum_tol) noexcept {
    if (!probs || n == 0) {
        ConservationReport rep{};
        rep.code = INV_EMPTY_INPUT;
        return rep;
    }
    if (n > MAX_FFI_ELEMS) {
        ConservationReport rep{};
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
    return check_probability_simplex(std::span<const double>(probs, n), sum_tol);
}

inline ExactConservationReport check_exact_integer_conservation(
    const int64_t* counts, std::size_t n, int64_t expected_total
) noexcept {
    if (!counts || n == 0) {
        ExactConservationReport rep{};
        rep.expected_sum = expected_total;
        rep.code = INV_EMPTY_INPUT;
        return rep;
    }
    if (n > MAX_FFI_ELEMS) {
        ExactConservationReport rep{};
        rep.expected_sum = expected_total;
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
    return check_exact_integer_conservation(std::span<const int64_t>(counts, n), expected_total);
}

inline Rung1CalibrationReport evaluate_discrete_gaussian_calibration(
    const double* probs, std::size_t n, int32_t w_min, double sigma2
) noexcept {
    if (!probs || n == 0) {
        Rung1CalibrationReport rep{};
        rep.code = INV_EMPTY_INPUT;
        return rep;
    }
    if (n > MAX_FFI_ELEMS) {
        Rung1CalibrationReport rep{};
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
    try {
        return evaluate_discrete_gaussian_calibration(std::span<const double>(probs, n), w_min, sigma2);
    } catch (...) {
        Rung1CalibrationReport rep{};
        rep.code = INV_OUT_OF_DOMAIN;
        return rep;
    }
}

inline SeamDecision guarded_flux_kernel_handoff(
    Rung1CalibrationReport cal,
    const double* cov_2x2_row_major,
    double flux_phi,
    SeamPolicy policy
) noexcept {
    if (!cov_2x2_row_major) {
        SeamDecision dec{};
        dec.code = SEAM_REJECT_INDEFINITE_COV;
        dec.allowed = false;
        dec.deterministic_output = 0.0;
        return dec;
    }
    try {
        return guarded_flux_kernel_handoff(cal, std::span<const double, 4>(cov_2x2_row_major, 4), flux_phi, policy);
    } catch (...) {
        SeamDecision dec{};
        dec.code = SEAM_REJECT_INDEFINITE_COV;
        dec.allowed = false;
        dec.deterministic_output = 0.0;
        return dec;
    }
}

inline void build_adjacency_matrix(double* out_24x24) noexcept {
    if (out_24x24) build_adjacency_matrix(std::span<double, 576>(out_24x24, 576));
}

inline void build_laplacian_matrix(double* out_24x24) noexcept {
    if (out_24x24) build_laplacian_matrix(std::span<double, 576>(out_24x24, 576));
}

inline void build_tonnetz_gram(double* out_2x2) noexcept {
    if (out_2x2) build_tonnetz_gram(std::span<double, 4>(out_2x2, 4));
}

inline void build_tonnetz_covariance_per_step(double* out_2x2) noexcept {
    if (out_2x2) build_tonnetz_covariance_per_step(std::span<double, 4>(out_2x2, 4));
}

inline void build_twisted_adjacency_complex(double phi, double* out_interleaved_24x24) noexcept {
    if (out_interleaved_24x24) {
        build_twisted_adjacency_complex(phi, std::span<double, 1152>(out_interleaved_24x24, 1152));
    }
}

} // namespace ergentics
