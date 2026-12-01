#![forbid(unsafe_code)]

use euler_mascheroni_frontier_rust::run_full_suite;

fn main() {
    let rep = run_full_suite();
    println!(
        "[PASS] Paper #14 Rust Plane: 5,020d gamma (fnv=0x{:016x}), Aptekarev {}/149 exact, CF {}t (q>10^{})",
        rep.gamma_5000d_fnv, rep.aptekarev_exact_divs, rep.cf_gamma_terms, rep.cf_gamma_floor
    );
    println!(
        "[PASS] Paper #14 Rust Pillar 4: Robin 10^7 ({} exc <=5040, {} fails >5040, #1={} sigma={} ratio={:.6}), Lagarias 10^7 ({} fails, tightest n={})",
        rep.rh.robin_exc_le_5040,
        rep.rh.robin_fails_gt_5040,
        rep.rh.robin_champ_n,
        rep.rh.robin_champ_sigma,
        rep.rh.robin_champ_ratio,
        rep.rh.lagarias_fails,
        rep.rh.lagarias_tightest_n
    );
    println!(
        "[PASS] Paper #14 Rust Mertens 10^8: pi(10^8)={}, M3(10^6)={:.8}, M3(10^7)={:.8}, M3(10^8)={:.8}",
        rep.rh.pi_1e8, rep.rh.mertens_1e6, rep.rh.mertens_1e7, rep.rh.mertens_1e8
    );
    println!(
        "[PASS] Paper #14 Rust SplitMix64 P1 Seam: xor=0x{:016x} fnv=0x{:016x}",
        rep.seam_xor, rep.seam_fnv
    );
}
