// SPDX-License-Identifier: MIT
#pragma once
#include <cstdint>

namespace ergentics {

struct AckermannDigest {
    uint64_t seam_xor;
    uint64_t seam_fnv;
    uint64_t checks_passed;
    bool all_ok;
};

/// Ackermann membership `i in_A n` iff bit `i` of `n` is `1`.
inline constexpr bool ackermann_mem(uint64_t i, uint64_t n) noexcept {
    return i < 64 && (((n >> i) & uint64_t{1}) == uint64_t{1});
}

/// Ackermann pairing `{a, b}` for `a, b < 64`.
inline constexpr uint64_t ackermann_pair(uint64_t a, uint64_t b) noexcept {
    if (a >= 64 || b >= 64) return 0;
    return (uint64_t{1} << a) | (uint64_t{1} << b);
}

/// Ackermann arbitrary union `Union(a) = OR_{y in_A a} y`.
inline constexpr uint64_t ackermann_union(uint64_t a) noexcept {
    uint64_t u = 0;
    for (uint64_t y = 0; y < 64; ++y) {
        if (ackermann_mem(y, a)) {
            u |= y;
        }
    }
    return u;
}

/// Ackermann bounded separation `{x in_A a | x % 2 == 0}`.
inline constexpr uint64_t ackermann_sep_even(uint64_t a) noexcept {
    uint64_t b = 0;
    for (uint64_t x = 0; x < 64; ++x) {
        if (ackermann_mem(x, a) && (x % 2 == 0)) {
            b |= (uint64_t{1} << x);
        }
    }
    return b;
}

/// Ackermann foundation witness: smallest member `y` of non-empty `n` (`y in_A n` and `y cap n = 0`).
inline constexpr uint64_t ackermann_foundation_min(uint64_t n) noexcept {
    for (uint64_t y = 0; y < 64; ++y) {
        if (ackermann_mem(y, n)) return y;
    }
    return 64;
}

inline constexpr uint64_t ackermann_splitmix64(uint64_t x) noexcept {
    uint64_t z = x + 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

inline constexpr uint64_t ackermann_fnv_step(uint64_t h, uint64_t v) noexcept {
    for (int i = 0; i < 8; ++i) {
        h ^= (v >> (i * 8)) & 0xFFULL;
        h *= 0x100000001B3ULL;
    }
    return h;
}

/// Lane 1 (Pure C++20) deterministic Ackermann ZFC - Inf Triple-Check sweep.
inline AckermannDigest ackermann_zfc_sweep_cxx() noexcept {
    uint64_t state = 0x41434B45524D414EULL; // "ACKERMAN"
    uint64_t xor_acc = 0;
    uint64_t fnv = 0xCBF29CE484222325ULL;
    uint64_t passed = 0;
    bool ok = true;

    for (uint64_t a = 0; a < 32; ++a) {
        uint64_t u = ackermann_union(a);
        uint64_t sep = ackermann_sep_even(a);
        if (a > 0) {
            uint64_t y = ackermann_foundation_min(a);
            if (!ackermann_mem(y, a) || (y & a) != 0) ok = false;
        }
        // Verify pairing with b = (a * 7 + 3) % 32
        uint64_t b = (a * 7 + 3) % 32;
        uint64_t p = ackermann_pair(a, b);
        if (!ackermann_mem(a, p) || !ackermann_mem(b, p)) ok = false;
        // Verify bounded separation subset invariant
        if ((sep & ~a) != 0) ok = false;

        uint64_t record = u ^ (sep << 16) ^ (p << 32) ^ a;
        state = ackermann_splitmix64(state ^ record);
        xor_acc ^= state;
        fnv = ackermann_fnv_step(fnv, record);
        passed += 1;
    }
    return AckermannDigest{xor_acc, fnv, passed, ok};
}

} // namespace ergentics
