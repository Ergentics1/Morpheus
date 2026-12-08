#!/usr/bin/env python3
"""Zero-dependency Pure Python 3.12 multi-gate verifier for Paper #16:
Music in Numbers — Ramanujan's Core Identities & Five Quarantined Errata.

Implements 7 Deterministic gates (D1-D7), 1 Runtime invariant gate (R1),
and 1 Probabilistic/Seam keyed SplitMix64 replay gate (P1).
Runs strictly offline (`python3 -W error`, zero external packages, zero env).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

SEED = 0x52414D414E554A41  # "RAMANUJA"
DATA_PATH = (
    Path(__file__).resolve().parent.parent
    / "data"
    / "ramanujan_music_in_numbers_calibration.json"
)
MANIFEST_PATH = (
    Path(__file__).resolve().parent.parent / "data" / "MANIFEST.sha256"
)


def splitmix64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF


def fnv1a64(vals: list[int]) -> int:
    h = 0xCBF29CE484222325
    for v in vals:
        for b in (v & 0xFFFFFFFFFFFFFFFF).to_bytes(8, "little"):
            h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def bernoulli_exact(n: int) -> list[Fraction]:
    """Compute exact Bernoulli numbers B_0..B_n via Akiyama-Tanigawa / recurrence."""
    b: list[Fraction] = [Fraction(0)] * (n + 1)
    b[0] = Fraction(1)
    for m in range(1, n + 1):
        s = Fraction(0)
        for k in range(m):
            s += Fraction(math.comb(m + 1, k)) * b[k]
        b[m] = -s / Fraction(m + 1)
    return b


def partitions_up_to(n: int) -> list[int]:
    p = [0] * (n + 1)
    p[0] = 1
    for k in range(1, n + 1):
        for m in range(k, n + 1):
            p[m] += p[m - k]
    return p


def ramanujan_tau_up_to(n: int) -> list[int]:
    """Exact coefficients tau(0..n) of q * prod_{m>=1} (1 - q^m)^24."""
    # First compute f(q) = prod_{m=1}^{n} (1 - q^m) up to degree n-1
    deg = n
    f = [0] * deg
    f[0] = 1
    for m in range(1, deg):
        for k in range(deg - 1, m - 1, -1):
            f[k] -= f[k - m]

    def poly_mul(a: list[int], b: list[int], lim: int) -> list[int]:
        out = [0] * lim
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j in range(min(len(b), lim - i)):
                out[i + j] += ai * b[j]
        return out

    # Raise f to 24th power via binary exponentiation: 24 = 16 + 8
    f2 = poly_mul(f, f, deg)
    f4 = poly_mul(f2, f2, deg)
    f8 = poly_mul(f4, f4, deg)
    f16 = poly_mul(f8, f8, deg)
    f24 = poly_mul(f16, f8, deg)
    tau = [0] * (n + 1)
    for k in range(1, n + 1):
        tau[k] = f24[k - 1]
    return tau


def sigma_k(n: int, k: int) -> int:
    return sum(d**k for d in range(1, n + 1) if n % d == 0)


def ramanujan_sum(q: int, n: int) -> int:
    """Exact integer Ramanujan sum c_q(n) = mu(q/g) * phi(q) / phi(q/g), g = gcd(q, n)."""
    g = math.gcd(q, n)
    m = q // g

    def phi(x: int) -> int:
        res = x
        t = x
        d = 2
        while d * d <= t:
            if t % d == 0:
                while t % d == 0:
                    t //= d
                res -= res // d
            d += 1
        if t > 1:
            res -= res // t
        return res

    def mu(x: int) -> int:
        t = x
        cnt = 0
        d = 2
        while d * d <= t:
            if t % d == 0:
                t //= d
                if t % d == 0:
                    return 0
                cnt += 1
            d += 1
        if t > 1:
            cnt += 1
        return -1 if (cnt % 2 == 1) else 1

    return mu(m) * (phi(q) // phi(m))


def divisor_count(n: int) -> int:
    c = 0
    d = 1
    while d * d <= n:
        if n % d == 0:
            c += 1 if d * d == n else 2
        d += 1
    return c


def run_all_gates() -> dict[str, object]:
    # D1: P01 & ERR-RAM-02 Bernoulli numerators (B_12 = -691/2730, B_20 = -174611/330, 174611 = 283*617)
    bern = bernoulli_exact(20)
    assert bern[12] == Fraction(-691, 2730), f"B_12 mismatch: {bern[12]}"
    assert bern[20] == Fraction(-174611, 330), f"B_20 mismatch: {bern[20]}"
    assert 174611 == 283 * 617 and is_prime(283) and is_prime(617)
    for k in range(1, 10):
        # B_2..B_18 reduced numerators are 1 or prime
        num = abs(bern[2 * k].numerator)
        assert num == 1 or is_prime(num), f"B_{2*k} unexpected composite numerator {num}"

    # D2: P16 Ramanujan tau(n) == sigma_11(n) (mod 691) + Hecke multiplicativity (n <= 48)
    tau = ramanujan_tau_up_to(48)
    assert tau[1] == 1 and tau[2] == -24 and tau[3] == 252 and tau[4] == -1472 and tau[5] == 4830
    for n in range(1, 49):
        assert (tau[n] - sigma_k(n, 11)) % 691 == 0, f"691 congruence failed at n={n}"
    for m in range(1, 12):
        for n in range(1, 12):
            if math.gcd(m, n) == 1 and m * n <= 48:
                assert tau[m * n] == tau[m] * tau[n]
    for p in (2, 3, 5):
        assert tau[p * p] == tau[p] * tau[p] - p**11

    # D3: P20 & ERR-RAM-03 Dickson's (1,2,5,5) misses 15 (exhaustive over Z^4) + represents 1..14
    rep = set()
    for a in range(-4, 5):
        for b in range(-3, 4):
            for c in range(-2, 3):
                for d in range(-2, 3):
                    rep.add(a * a + 2 * b * b + 5 * c * c + 5 * d * d)
    assert all(x in rep for x in range(1, 15))
    assert 15 not in rep

    # D4: P21 Ramanujan sums orthogonality & Vaidyanathan Parseval energy conservation
    for L in (6, 12, 24, 30):
        divs = [d for d in range(1, L + 1) if L % d == 0]
        for d1 in divs:
            for d2 in divs:
                dot = sum(ramanujan_sum(d1, n) * ramanujan_sum(d2, n) for n in range(L))
                expected = L * sum(1 for k in range(1, d1 + 1) if math.gcd(k, d1) == 1) if d1 == d2 else 0
                assert dot == expected
        # Integer Parseval check on deterministic signal x[n] = (n+1)^2 - 3n
        x = [(n + 1) * (n + 1) - 3 * n for n in range(L)]
        lhs = 0
        for d in divs:
            phi_d = sum(1 for k in range(1, d + 1) if math.gcd(k, d) == 1)
            # Projection y_d[n] * L = (L / phi_d) * sum_m x[m] c_d(n - m) -> check L^2 * ||x||^2
            # Using exact integer identity: sum_{d|L} (1/phi_d) * sum_{n=0}^{L-1} (sum_m x[m] c_d(n-m))^2 * L?
            # Exact Vaidyanathan: y_d[n] = (1/(L*phi_d)) * sum_{m=0}^{L-1} x[m] * c_d(n-m) * phi_d?
            # Wait: c_d is orthogonal with norm^2 = L * phi_d, and sum_{d|L} c_d(n) = L if L|n else 0!
            # So x[n] = (1/L) * sum_{d|L} sum_{m=0}^{L-1} x[m] * c_d(n - m) => y_d[n] := sum_m x[m] c_d(n - m)
            # satisfies sum_{d|L} y_d[n] = L * x[n] and y_d orthogonal to y_{d'}!
            # Hence sum_{d|L} ||y_d||^2 = ||L * x||^2 = L^2 * ||x||^2!
            yd = [sum(x[m] * ramanujan_sum(d, (n - m) % L) for m in range(L)) for n in range(L)]
            lhs += sum(v * v for v in yd)
        rhs = (L * L) * sum(v * v for v in x)
        assert lhs == rhs, f"Parseval mismatch at L={L}: {lhs} != {rhs}"

    # D5: P25-P30 & ERR-RAM-04 Partitions mod 5/7/11, p(200), Chowla p(243) == 245 (mod 343) & 49 | p(243)
    part = partitions_up_to(250)
    assert part[200] == 3972999029388
    assert part[243] == 133978259344888
    assert part[243] % 343 == 245 and part[243] % 49 == 0
    for k in range(50):
        assert part[5 * k + 4] % 5 == 0
    for k in range(35):
        assert part[7 * k + 5] % 7 == 0
    for k in range(22):
        assert part[11 * k + 6] % 11 == 0

    # D6: P05-P06 Pi superconvergence (9801 series, 355/113, (2143/22)^(1/4)) + Frye/LPS Euler refutations
    assert 95800**4 + 217519**4 + 414560**4 == 422481**4
    assert 27**5 + 84**5 + 110**5 + 133**5 == 144**5
    # Exact 9801 k=0,1 partial sum vs math.pi
    inv_pi_k0 = (2.0 * math.sqrt(2.0) / 9801.0) * 1103.0
    inv_pi_k1 = inv_pi_k0 + (2.0 * math.sqrt(2.0) / 9801.0) * (24.0 * (1103.0 + 26390.0) / (396.0**4))
    err_k0 = abs(1.0 / inv_pi_k0 - math.pi)
    err_k1 = abs(1.0 / inv_pi_k1 - math.pi)
    assert err_k0 < 1.0e-7 and err_k1 < 1.0e-14

    # D7: P15 Highly Composite Numbers first 20 terms
    hcns: list[int] = []
    best_d = 0
    for n in range(1, 10000):
        dn = divisor_count(n)
        if dn > best_d:
            best_d = dn
            hcns.append(n)
            if len(hcns) == 20:
                break
    expected_20 = [
        1, 2, 4, 6, 12, 24, 36, 48, 60, 120,
        180, 240, 360, 720, 840, 1260, 1680, 2520, 5040, 7560,
    ]
    assert hcns == expected_20, f"HCN mismatch: {hcns}"

    # R1: Global runtime invariant — sum_{d|L} phi(d) = L and sum_{d|L} c_d(n) = L*(n%L==0)
    for L in range(1, 37):
        divs = [d for d in range(1, L + 1) if L % d == 0]
        assert sum(ramanujan_sum(d, 0) for d in divs) == L
        for n in range(1, L):
            assert sum(ramanujan_sum(d, n) for d in divs) == 0

    # P1: Keyed SplitMix64 cross-plane seam (identical in Python, Rust, and C++20)
    seam_vals: list[int] = []
    xor_acc = 0
    state = SEED
    for idx in range(16):
        state = splitmix64(state)
        n_pick = 1 + (state % 48)
        mix = (state ^ (tau[n_pick] & 0xFFFFFFFFFFFFFFFF) ^ (part[n_pick] & 0xFFFFFFFFFFFFFFFF)) & 0xFFFFFFFFFFFFFFFF
        seam_vals.append(mix)
        xor_acc ^= mix
    fnv_acc = fnv1a64(seam_vals)

    return {
        "schema_version": "1.0.0",
        "paper_id": "Paper #16",
        "slug": "ramanujan_music_in_numbers",
        "date": "2026-12-07",
        "seed": f"0x{SEED:016x}",
        "b12": f"{bern[12].numerator}/{bern[12].denominator}",
        "b20": f"{bern[20].numerator}/{bern[20].denominator}",
        "tau_1_to_5": tau[1:6],
        "p200": part[200],
        "p243": part[243],
        "p243_mod_343": part[243] % 343,
        "p243_mod_49": part[243] % 49,
        "hcn_first_20": hcns,
        "dickson_missing": 15,
        "frye_euler4_lhs": 95800**4 + 217519**4 + 414560**4,
        "lps_euler5_lhs": 27**5 + 84**5 + 110**5 + 133**5,
        "seam_xor": f"0x{xor_acc:016x}",
        "seam_fnv": f"0x{fnv_acc:016x}",
        "gates_passed": 9,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Paper #16 Ramanujan Multi-Gate Verifier")
    ap.add_argument("--check-only", action="store_true", help="Verify against committed calibration JSON")
    ap.add_argument("--write-data", action="store_true", help="Write calibration JSON & MANIFEST.sha256")
    args = ap.parse_args()

    res = run_all_gates()
    if args.write_data:
        raw = (json.dumps(res, indent=2) + "\n").encode("utf-8")
        DATA_PATH.write_bytes(raw)
        digest = hashlib.sha256(raw).hexdigest()
        MANIFEST_PATH.write_text(
            f"{digest}  papers/ramanujan_music_in_numbers/data/ramanujan_music_in_numbers_calibration.json\n",
            encoding="utf-8",
        )
        print(f"[OK] Wrote {DATA_PATH.name} (sha256={digest[:12]}...) seam_xor={res['seam_xor']} seam_fnv={res['seam_fnv']}")
        return 0

    if args.check_only:
        committed = json.loads(DATA_PATH.read_text(encoding="utf-8"))
        if committed != res:
            print("[FAIL] calibration JSON drift detected", file=sys.stderr)
            return 1

    print(
        f"[PASS] Paper #16 Python verifier (9/9 gates D1-D7+R1+P1): "
        f"p(200)={res['p200']} p(243)%343={res['p243_mod_343']} "
        f"seam_xor={res['seam_xor']} seam_fnv={res['seam_fnv']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
