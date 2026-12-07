// Freestanding zero-heap zero-pointer C++20 oracle for Paper #16:
// Music in Numbers — Ramanujan's Core Identities & Five Quarantined Errata.
#include <array>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>

namespace {

constexpr std::uint64_t kSeed = 0x52414D414E554A41ULL;

constexpr std::uint64_t splitmix64(std::uint64_t x) noexcept {
  x += 0x9E3779B97F4A7C15ULL;
  std::uint64_t z = x;
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
  return z ^ (z >> 31);
}

std::uint64_t fnv1a64(const std::array<std::uint64_t, 16>& vals) noexcept {
  std::uint64_t h = 0xCBF29CE484222325ULL;
  for (std::uint64_t v : vals) {
    for (int b = 0; b < 8; ++b) {
      const std::uint8_t byte = static_cast<std::uint8_t>((v >> (8 * b)) & 0xFFU);
      h = (h ^ byte) * 0x00000100000001B3ULL;
    }
  }
  return h;
}

constexpr bool is_prime(std::uint64_t n) noexcept {
  if (n < 2) return false;
  for (std::uint64_t d = 2; d * d <= n; ++d) {
    if (n % d == 0) return false;
  }
  return true;
}

constexpr int gcd_i(int a, int b) noexcept {
  while (b != 0) {
    int t = a % b;
    a = b;
    b = t;
  }
  return a;
}

constexpr int phi_i(int x) noexcept {
  int res = x;
  for (int d = 2; d * d <= x; ++d) {
    if (x % d == 0) {
      while (x % d == 0) x /= d;
      res -= res / d;
    }
  }
  if (x > 1) res -= res / x;
  return res;
}

constexpr int mu_i(int x) noexcept {
  int cnt = 0;
  for (int d = 2; d * d <= x; ++d) {
    if (x % d == 0) {
      x /= d;
      if (x % d == 0) return 0;
      ++cnt;
    }
  }
  if (x > 1) ++cnt;
  return (cnt % 2 == 1) ? -1 : 1;
}

constexpr int ramanujan_sum(int q, int n) noexcept {
  const int g = gcd_i(q, n);
  const int m = q / g;
  return mu_i(m) * (phi_i(q) / phi_i(m));
}

struct U128 {
  std::uint64_t hi;
  std::uint64_t lo;
};

constexpr U128 u128_add(U128 a, U128 b) noexcept {
  const std::uint64_t lo = a.lo + b.lo;
  const std::uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
  return {a.hi + b.hi + carry, lo};
}

constexpr U128 u128_mul64(std::uint64_t a, std::uint64_t b) noexcept {
  const std::uint64_t a_lo = a & 0xFFFFFFFFULL;
  const std::uint64_t a_hi = a >> 32;
  const std::uint64_t b_lo = b & 0xFFFFFFFFULL;
  const std::uint64_t b_hi = b >> 32;
  const std::uint64_t p0 = a_lo * b_lo;
  const std::uint64_t p1 = a_lo * b_hi;
  const std::uint64_t p2 = a_hi * b_lo;
  const std::uint64_t p3 = a_hi * b_hi;
  const std::uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
  const std::uint64_t lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
  const std::uint64_t hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
  return {hi, lo};
}

constexpr U128 pow4_u128(std::uint64_t x) noexcept {
  const std::uint64_t sq = x * x;
  return u128_mul64(sq, sq);
}

constexpr std::array<std::int64_t, 48> poly_mul_48(
    const std::array<std::int64_t, 48>& a, const std::array<std::int64_t, 48>& b) noexcept {
  std::array<std::int64_t, 48> out{};
  for (std::size_t i = 0; i < 48; ++i) {
    if (a[i] == 0) continue;
    for (std::size_t j = 0; i + j < 48; ++j) {
      out[i + j] += a[i] * b[j];
    }
  }
  return out;
}

}  // namespace

int main() {
  // C1: ERR-RAM-02 174611 = 283 * 617
  if (174611ULL != 283ULL * 617ULL || !is_prime(283) || !is_prime(617)) {
    std::fprintf(stderr, "FAIL C1\n");
    return 1;
  }

  // C2: P16 Ramanujan tau(1..48) == sigma_11 (mod 691)
  std::array<std::int64_t, 48> f{};
  f[0] = 1;
  for (std::size_t m = 1; m < 48; ++m) {
    for (std::size_t k = 47; k >= m; --k) {
      f[k] -= f[k - m];
    }
  }
  const auto f2 = poly_mul_48(f, f);
  const auto f4 = poly_mul_48(f2, f2);
  const auto f8 = poly_mul_48(f4, f4);
  const auto f16 = poly_mul_48(f8, f8);
  const auto f24 = poly_mul_48(f16, f8);
  std::array<std::int64_t, 49> tau{};
  for (std::size_t k = 1; k <= 48; ++k) tau[k] = f24[k - 1];
  if (tau[1] != 1 || tau[2] != -24 || tau[3] != 252 || tau[4] != -1472 || tau[5] != 4830) {
    std::fprintf(stderr, "FAIL C2a\n");
    return 1;
  }
  for (int n = 1; n <= 48; ++n) {
    std::int64_t s11 = 0;
    for (int d = 1; d <= n; ++d) {
      if (n % d == 0) {
        std::int64_t p = 1;
        for (int e = 0; e < 11; ++e) p = (p * (d % 691)) % 691;
        s11 = (s11 + p) % 691;
      }
    }
    std::int64_t diff = (tau[static_cast<std::size_t>(n)] - s11) % 691;
    if (diff < 0) diff += 691;
    if (diff != 0) {
      std::fprintf(stderr, "FAIL C2b\n");
      return 1;
    }
  }

  // C3: ERR-RAM-03 Dickson (1,2,5,5) represents 1..14 and misses 15
  std::array<bool, 16> seen{};
  for (int a = -4; a <= 4; ++a)
    for (int b = -3; b <= 3; ++b)
      for (int c = -2; c <= 2; ++c)
        for (int d = -2; d <= 2; ++d) {
          const int v = a * a + 2 * b * b + 5 * c * c + 5 * d * d;
          if (v >= 0 && v < 16) seen[static_cast<std::size_t>(v)] = true;
        }
  for (std::size_t x = 1; x <= 14; ++x) {
    if (!seen[x]) { std::fprintf(stderr, "FAIL C3a\n"); return 1; }
  }
  if (seen[15]) { std::fprintf(stderr, "FAIL C3b\n"); return 1; }

  // C4: P21 Ramanujan sums Parseval for L = 12, 24
  for (int L : {12, 24}) {
    std::array<std::int64_t, 24> x{};
    std::int64_t x2 = 0;
    for (int n = 0; n < L; ++n) {
      const std::int64_t ni = n;
      x[static_cast<std::size_t>(n)] = (ni + 1) * (ni + 1) - 3 * ni;
      x2 += x[static_cast<std::size_t>(n)] * x[static_cast<std::size_t>(n)];
    }
    std::int64_t lhs = 0;
    for (int d = 1; d <= L; ++d) {
      if (L % d != 0) continue;
      for (int n = 0; n < L; ++n) {
        std::int64_t yd = 0;
        for (int m = 0; m < L; ++m) {
          yd += x[static_cast<std::size_t>(m)] * ramanujan_sum(d, (n + L - m) % L);
        }
        lhs += yd * yd;
      }
    }
    if (lhs != static_cast<std::int64_t>(L) * L * x2) {
      std::fprintf(stderr, "FAIL C4\n");
      return 1;
    }
  }

  // C5: P25-P30 & ERR-RAM-04 Partitions up to 250 + Chowla p(243)
  std::array<std::uint64_t, 251> part{};
  part[0] = 1;
  for (std::size_t k = 1; k <= 250; ++k) {
    for (std::size_t m = k; m <= 250; ++m) {
      part[m] += part[m - k];
    }
  }
  if (part[200] != 3972999029388ULL || part[243] != 133978259344888ULL ||
      part[243] % 343 != 245 || part[243] % 49 != 0) {
    std::fprintf(stderr, "FAIL C5\n");
    return 1;
  }

  // C6: Hardware FENV outward bracket on Ramanujan's 9801 1/pi k=0 term + Frye/LPS Euler
  volatile double two = 2.0;
  volatile double c_num = 2206.0;
  volatile double c_den = 9801.0;
  std::fesetround(FE_DOWNWARD);
  const double s2_lo = std::sqrt(two);
  const double inv_pi_lo = (c_num * s2_lo) / c_den;
  std::fesetround(FE_UPWARD);
  const double s2_hi = std::sqrt(two);
  const double inv_pi_hi = (c_num * s2_hi) / c_den;
  std::fesetround(FE_TONEAREST);
  if (!(s2_lo < s2_hi && inv_pi_lo < inv_pi_hi && inv_pi_lo > 0.318309 && inv_pi_hi < 0.318310)) {
    std::fprintf(stderr, "FAIL C6a\n");
    return 1;
  }
  const U128 f4_lhs = u128_add(
      u128_add(pow4_u128(95800ULL), pow4_u128(217519ULL)),
      pow4_u128(414560ULL));
  const U128 f4_rhs = pow4_u128(422481ULL);
  if (f4_lhs.hi != f4_rhs.hi || f4_lhs.lo != f4_rhs.lo) {
    std::fprintf(stderr, "FAIL C6b\n");
    return 1;
  }

  // P1: Bit-exact SplitMix64 seam
  std::array<std::uint64_t, 16> seam{};
  std::uint64_t xor_acc = 0;
  std::uint64_t state = kSeed;
  for (std::size_t idx = 0; idx < 16; ++idx) {
    state = splitmix64(state);
    const std::size_t n_pick = 1 + static_cast<std::size_t>(state % 48);
    const std::uint64_t mix = state ^ static_cast<std::uint64_t>(tau[n_pick]) ^
                              part[n_pick];
    seam[idx] = mix;
    xor_acc ^= mix;
  }
  const std::uint64_t fnv_acc = fnv1a64(seam);
  std::printf("[PASS] Paper #16 C++20 FENV oracle (6/6 gates): seam_xor=0x%016llx seam_fnv=0x%016llx\n",
              static_cast<unsigned long long>(xor_acc),
              static_cast<unsigned long long>(fnv_acc));
  return 0;
}
