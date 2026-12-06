#pragma once
#include <cstddef>
#include <cstdint>
#include <span>

namespace ergentics {

// D-Type summation report comparing naive, reverse, Kahan, and Neumaier orders.
struct SummationSweepResult {
    double naive_forward;
    double naive_reverse;
    double kahan;
    double neumaier;
    double max_order_spread;
    bool all_finite;
};

// Exact integer arithmetic & anti-cancellation summation primitives (zero raw pointers).
int32_t mobius_mu(int32_t n);
int64_t gcd_i64(int64_t a, int64_t b);
double sum_naive_forward(std::span<const double> xs);
double sum_naive_reverse(std::span<const double> xs);
double sum_kahan(std::span<const double> xs);
double sum_neumaier(std::span<const double> xs);
SummationSweepResult run_summation_sweep(std::span<const double> xs);

} // namespace ergentics
