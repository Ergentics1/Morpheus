# Horizon Synthesis — Piece I: Shape-Controlled Gravitational Propulsion (`v1.7.3`)

Synthesizes and reconciles frozen clean-room working papers [`WP 030`](../../wp030_shape_propulsion/) and [`WP 031`](../../wp031_3d_j2_hil/) under unified physical conventions (WGS84 $R_\oplus = 6{,}378.137\text{ km}$, equilateral-pole Hopf basis $w_\pm$, canonical collinear polar inertia $I_0 = \frac23 M L^2$, and mechanical spring-drum hub flight baseline), upgraded to Morpheus's full **4-plane zero-unsafe + Mathlib4 `v4.36.0` / 3-kernel Palomar** gold standard.

## Files

| Path | Role |
|---|---|
| [`paper/piece1_propulsion_hardware.tex`](paper/piece1_propulsion_hardware.tex) | Canonical AMS `LaTeX` source (`v1.7.3`, `POLICY.md §5.7` graduated, `0` warnings, `0` overfull hboxes) |
| [`paper/references.bib`](paper/references.bib) / [`paper/piece1_propulsion_hardware.bbl`](paper/piece1_propulsion_hardware.bbl) | Verified BibTeX bibliography (retaining NASA NTRS `19910012850` + `mathlib2020`) |
| [`paper/piece1_propulsion_hardware.pdf`](paper/piece1_propulsion_hardware.pdf) | Compiled monograph PDF with 3 embedded vector figures (`0` local path leaks) |
| [`arxiv/piece1-propulsion-hardware-arxiv.tar.gz`](arxiv/piece1-propulsion-hardware-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece1_propulsion_hardware.md`](piece1_propulsion_hardware.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror |
| [`formalization/`](formalization/) | **Plane 4b:** Lean `4.36.0` + Mathlib4 `v4.36.0` & 3-kernel Palomar package (`25/25` theorems ACCEPTED across `Lean + nanoda + con-ron` — `3/6` complete, `3/6` partial — `0 sorry`, `0 native_decide`) |
| [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp) | **Plane 1:** Freestanding zero-heap hardware-`FENV` (`FE_DOWNWARD`/`FE_UPWARD`) C++20 UBSan oracle (`6/6` PASS, `0`-byte `g++`/`clang++`/`UBSan` diff) |
| [`rust/`](rust/) | **Plane 2:** Zero-crate `#![forbid(unsafe_code)]` Pure Rust verifier (`8/8` tests & `7/7` CLI gates PASS under `-F unsafe_code -D warnings`) |
| [`code/piece1_sim.py`](code/piece1_sim.py) | **Plane 3:** Open zero-dependency Python 3.12 simulator (`7/7` D/R/P gates + vector figure generator + `--check-only` / `--no-figs`) |
| [`data/piece1_calibration.json`](data/piece1_calibration.json) | Live-emitted calibration table (`schema 1.1.0`, `MANIFEST.sha256` verified, bit-exact 3-plane `SplitMix64` seam `xor=0x9d460e1367514351`, `fnv=0x47b7cea848629049`) |

## Reproducibility

```bash
# Plane 3 (Python) + Data Model integrity
python3 papers/horizon_synthesis/piece1_propulsion_hardware/code/piece1_sim.py --check-only
sha256sum -c papers/horizon_synthesis/piece1_propulsion_hardware/data/MANIFEST.sha256

# Plane 2 (Zero-Crate Pure Rust, forbid unsafe_code)
RUSTFLAGS="-F unsafe_code -D warnings" cargo test --release \
  --manifest-path papers/horizon_synthesis/piece1_propulsion_hardware/rust/Cargo.toml

# Plane 1 (Freestanding Zero-Heap Hardware-FENV C++20 UBSan)
g++ -O2 -std=c++20 -frounding-math -ffp-contract=off -Wall -Wextra -Werror \
  -Wcast-qual -Wformat=2 -fno-strict-aliasing -fsanitize=undefined -fno-sanitize-recover=all \
  papers/horizon_synthesis/piece1_propulsion_hardware/cpp/fenv_oracle.cpp -o /tmp/hs1_fenv -lm && /tmp/hs1_fenv

# Plane 4b (Mathlib4 v4.36.0 & 3-Kernel Palomar Comparator)
python3 tests/palomar_audit.py --self-test --run-comparator \
  --package papers/horizon_synthesis/piece1_propulsion_hardware/formalization
```

## Resolved Audit Items & New Results (`v1.7.3`)

Resolves `NEG-W1`–`NEG-W6`, `NEG-W15`–`NEG-W18`, `NEG-W25`–`NEG-W27`, `NEG-W29`, the Lean-discovered Eq. (2.1) denominator-exponent erratum **`NEG-W31`**, the pre-Palomar hardening errata **`NEG-W32`** (Eq. 2.2 positive 3D MacCullagh quadrupole sign, Section 5.1 forward $\mathrm{SO}(3)$ 3-cycle + universal $+2\pi/3$ Rodrigues formula, Corollary 6.2 proof derivative factor, and Eq. 3.1 Jacobi alignment), all four Palomar Registry Round-1 editorial findings **`NEG-E19`** (explicit `3/6` complete / `3/6` partial scoping, general dynamical zero-spin Hopf kinetic wall `theorem_g1_zero_spin_rotational_wall`, dynamical König/Noether conservation + Grönwall out-of-plane uniqueness `dynamical_noether_and_plane_lock`, and constructive `C¹` `intervalIntegral` horizontal lift + FTC holonomy), and both Palomar Registry Round-2 findings **`NEG-E20`** (exact constant-latitude / fixed-quadrupole-amplitude kinematics with complex quadrupole $\chi$-invariance, zero-spin fixed-shape rigidity $\dot{\beta}=\dot{\chi}=0 \implies \dot{\theta}=0$, and forced longitude circulation $\dot{\chi}=-2\Omega/\cos\beta \neq 0$ in Theorem 3.3, plus explicit local neighborhood derivative link on `(-δ, δ)` and literal second-order Peano Taylor expansion `=o[nhds 0] t²` in Proposition 2.1) in place; proves **Theorem G1** (Hopf kinetic-energy wall & Correspondence Kernel `K4`), **Theorem G4** (exact algebraic irrational `37,000√15/14,553 ≈ 9.85×` floor, certified $q=0.80$/$0.90$ brackets, & `740/33 ≈ 22.4×` mechanical-hub bypass), and **Corollary 6.2** (universal dimensional cancellation of $(I_0, \mu, r_p, \pi)$ and unique all-orbit cubic global minimum $e^*_{G4} \approx 0.181083$ proving $> 9.3215\times$ (`> 9.32×`) across all Keplerian orbits). Internal `Swift++` (*Epsilon*) ledgers `INT-030` and `INT-031` are preserved in Appendix A.
