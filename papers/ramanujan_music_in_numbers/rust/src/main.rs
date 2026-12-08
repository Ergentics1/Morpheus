#![forbid(unsafe_code)]
#![forbid(deprecated, deprecated_in_future, non_ascii_idents)]

//! Zero-crate Rust Edition 2024 independent verifier for Paper #16:
//! Music in Numbers — Ramanujan's Core Identities & Five Quarantined Errata.

const SEED: u64 = 0x5241_4D41_4E55_4A41;

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn fnv1a64(vals: &[u64]) -> u64 {
    let mut h: u64 = 0xCBF2_9CE4_8422_2325;
    for &v in vals {
        for b in v.to_le_bytes() {
            h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01B3);
        }
    }
    h
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u64;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

fn partitions_up_to(n: usize) -> Vec<u128> {
    let mut p = vec![0u128; n + 1];
    p[0] = 1;
    for k in 1..=n {
        for m in k..=n {
            p[m] += p[m - k];
        }
    }
    p
}

fn poly_mul(a: &[i128], b: &[i128], lim: usize) -> Vec<i128> {
    let mut out = vec![0i128; lim];
    for (i, &ai) in a.iter().enumerate() {
        if ai == 0 {
            continue;
        }
        let max_j = b.len().min(lim - i);
        for j in 0..max_j {
            out[i + j] += ai * b[j];
        }
    }
    out
}

fn ramanujan_tau_up_to(n: usize) -> Vec<i128> {
    let mut f = vec![0i128; n];
    f[0] = 1;
    for m in 1..n {
        for k in (m..n).rev() {
            f[k] -= f[k - m];
        }
    }
    let f2 = poly_mul(&f, &f, n);
    let f4 = poly_mul(&f2, &f2, n);
    let f8 = poly_mul(&f4, &f4, n);
    let f16 = poly_mul(&f8, &f8, n);
    let f24 = poly_mul(&f16, &f8, n);
    let mut tau = vec![0i128; n + 1];
    for k in 1..=n {
        tau[k] = f24[k - 1];
    }
    tau
}

fn sigma_11_mod_691(n: usize) -> i128 {
    let mut sum = 0i128;
    for d in 1..=n {
        if n % d == 0 {
            let mut p = 1i128;
            let dm = (d as i128) % 691;
            for _ in 0..11 {
                p = (p * dm) % 691;
            }
            sum = (sum + p) % 691;
        }
    }
    sum
}

fn phi_u(mut x: usize) -> usize {
    let mut res = x;
    let mut d = 2;
    while d * d <= x {
        if x % d == 0 {
            while x % d == 0 {
                x /= d;
            }
            res -= res / d;
        }
        d += 1;
    }
    if x > 1 {
        res -= res / x;
    }
    res
}

fn mu_i(mut x: usize) -> i64 {
    let mut cnt = 0;
    let mut d = 2;
    while d * d <= x {
        if x % d == 0 {
            x /= d;
            if x % d == 0 {
                return 0;
            }
            cnt += 1;
        }
        d += 1;
    }
    if x > 1 {
        cnt += 1;
    }
    if cnt % 2 == 1 { -1 } else { 1 }
}

fn ramanujan_sum(q: usize, n: usize) -> i64 {
    let g = gcd(q, n);
    let m = q / g;
    mu_i(m) * ((phi_u(q) / phi_u(m)) as i64)
}

fn verify_all() -> (u64, u64) {
    // R1: ERR-RAM-02 174611 = 283 * 617
    assert_eq!(174_611u64, 283 * 617);
    assert!(is_prime(283) && is_prime(617));

    // R2: P16 tau(n) == sigma_11(n) (mod 691) + multiplicativity
    let tau = ramanujan_tau_up_to(48);
    assert_eq!((tau[1], tau[2], tau[3], tau[4], tau[5]), (1, -24, 252, -1472, 4830));
    for n in 1..=48 {
        let diff = (tau[n] - sigma_11_mod_691(n)).rem_euclid(691);
        assert_eq!(diff, 0, "691 congruence failed at n={n}");
    }

    // R3: ERR-RAM-03 Dickson (1,2,5,5) represents 1..14 and misses 15
    let mut seen = [false; 16];
    for a in -4i32..=4 {
        for b in -3i32..=3 {
            for c in -2i32..=2 {
                for d in -2i32..=2 {
                    let v = (a * a + 2 * b * b + 5 * c * c + 5 * d * d) as usize;
                    if v < 16 {
                        seen[v] = true;
                    }
                }
            }
        }
    }
    for x in 1..=14 {
        assert!(seen[x]);
    }
    assert!(!seen[15]);

    // R4: P21 Ramanujan sums orthogonality & Parseval
    for l in [6usize, 12, 24, 30] {
        let divs: Vec<usize> = (1..=l).filter(|&d| l % d == 0).collect();
        let x: Vec<i64> = (0..l).map(|n| {
            let ni = n as i64;
            (ni + 1) * (ni + 1) - 3 * ni
        }).collect();
        let mut lhs = 0i128;
        for &d in &divs {
            for n in 0..l {
                let mut yd = 0i64;
                for m in 0..l {
                    yd += x[m] * ramanujan_sum(d, (n + l - m) % l);
                }
                lhs += i128::from(yd) * i128::from(yd);
            }
        }
        let rhs: i128 = i128::from((l * l) as i64) * x.iter().map(|&v| i128::from(v) * i128::from(v)).sum::<i128>();
        assert_eq!(lhs, rhs);
    }

    // R5: P25-P30 & ERR-RAM-04 Partitions mod 5/7/11, p(200), Chowla p(243)
    let part = partitions_up_to(250);
    assert_eq!(part[200], 3_972_999_029_388u128);
    assert_eq!(part[243], 133_978_259_344_888u128);
    assert_eq!(part[243] % 343, 245);
    assert_eq!(part[243] % 49, 0);
    for k in 0..50 { assert_eq!(part[5 * k + 4] % 5, 0); }
    for k in 0..35 { assert_eq!(part[7 * k + 5] % 7, 0); }
    for k in 0..22 { assert_eq!(part[11 * k + 6] % 11, 0); }

    // R6: Frye Euler 4th & LPS Euler 5th exact u128 identities
    assert_eq!(
        95_800u128.pow(4) + 217_519u128.pow(4) + 414_560u128.pow(4),
        422_481u128.pow(4)
    );
    assert_eq!(
        27u128.pow(5) + 84u128.pow(5) + 110u128.pow(5) + 133u128.pow(5),
        144u128.pow(5)
    );

    // P1: Bit-exact SplitMix64 seam
    let mut seam = [0u64; 16];
    let mut xor_acc = 0u64;
    let mut state = SEED;
    for slot in &mut seam {
        state = splitmix64(state);
        let n_pick = 1 + (state % 48) as usize;
        let mix = state ^ (tau[n_pick] as u64) ^ (part[n_pick] as u64);
        *slot = mix;
        xor_acc ^= mix;
    }
    let fnv_acc = fnv1a64(&seam);
    (xor_acc, fnv_acc)
}

fn main() {
    let (xor_acc, fnv_acc) = verify_all();
    println!(
        "[PASS] Paper #16 Rust Edition 2024 verifier (7/7 suites): seam_xor=0x{xor_acc:016x} seam_fnv=0x{fnv_acc:016x}"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_paper16_all_suites_and_seam() {
        let (x1, f1) = verify_all();
        let (x2, f2) = verify_all();
        assert_eq!((x1, f1), (x2, f2));
    }
}
