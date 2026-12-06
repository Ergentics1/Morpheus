# Horizon Synthesis — Piece I: Shape-Controlled Gravitational Propulsion (`v1.7.6`)

Synthesizes and reconciles frozen clean-room working papers [`WP 030`](../../wp030_shape_propulsion/) and [`WP 031`](../../wp031_3d_j2_hil/) under unified physical conventions (WGS84 $R_\oplus = 6{,}378.137\text{ km}$, equilateral-pole Hopf basis $w_\pm$, canonical collinear polar inertia $I_0 = \frac23 M L^2$, and mechanical spring-drum hub flight baseline), upgraded to Morpheus's full **4-plane zero-unsafe + Mathlib4 `v4.36.0` / 3-kernel Palomar** gold standard and finalized for **Hexagon Math** preprint submission.

## Files

| Path | Role |
|---|---|
| [`paper/piece1_propulsion_hardware.tex`](paper/piece1_propulsion_hardware.tex) | Canonical AMS `LaTeX` source (`v1.7.6`, `POLICY.md §5.7` graduated, clickable Code/Data/Mathlib4/AI disclosure, Remark 6.3 scope, `0` warnings, `0` overfull hboxes) |
| [`paper/references.bib`](paper/references.bib) / [`paper/piece1_propulsion_hardware.bbl`](paper/piece1_propulsion_hardware.bbl) | Verified BibTeX bibliography (incl. Iwai 1987, Montgomery 1993/1996/2015, Littlejohn & Reinsch 1997, NASA NTRS `19910012850`, `mathlib2020` DOI `10.1145/3372885.3373824`) |
| [`paper/piece1_propulsion_hardware.pdf`](paper/piece1_propulsion_hardware.pdf) | Compiled monograph PDF (`20 pp`) with 3 embedded vector figures (`0` local path leaks) |
| [`arxiv/piece1-propulsion-hardware-arxiv.tar.gz`](arxiv/piece1-propulsion-hardware-arxiv.tar.gz) | Neutral `0/0` arXiv source bundle (standalone `pdflatex`-verified) |
| [`piece1_propulsion_hardware.md`](piece1_propulsion_hardware.md) | 1-to-1 reconciled GitHub Flavored Markdown mirror |
| [`formalization/`](formalization/) | **Plane 4b:** Lean `4.36.0` + Mathlib4 `v4.36.0` & 3-kernel Palomar package (`30/30` theorems ACCEPTED across `Lean + nanoda + con-ron` — `4/7` complete, `3/7` partial, `0` unused `Prop` hyps via Gate `F8` — `0 sorry`, `0 native_decide`) |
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

## Resolved Audit Items & New Results (`v1.7.6`)

Resolves `NEG-W1`–`NEG-W6`, `NEG-W15`–`NEG-W18`, `NEG-W25`–`NEG-W27`, `NEG-W29`, **`NEG-W31`** (Eq. 2.1), **`NEG-W32`** (Eq. 2.2 MacCullagh sign, Section 5.1 forward $\mathrm{SO}(3)$ 3-cycle, Cor. 6.2 proof derivative, Eq. 3.1 Jacobi), **`NEG-E19`** (4/4 Palomar Round-1 items), **`NEG-E20`** (2/2 Palomar Round-2 kinematic & Peano-Taylor items), **`NEG-E21`** (2/2 Palomar Round-3 items: `MorpheusHS1.OrbitalWorkBridge` & classical three-body gauge-geometry positioning citing Iwai 1987, Montgomery 1993/1996/2015, Littlejohn & Reinsch 1997, Wisdom 2003, and Landis 1990/1992), **`NEG-E22`** (Palomar Round-4 editorial closure: Theorem 4.2 `thm:perturbed_orbit_gain` via `MorpheusHS1.TrajectoryErrorBound` `#29` & `MorpheusHS1.PerturbedOrbitGain` `#30` proving exact octupole remainder `3500 μ ρ_max³ / ‖R‖⁵` & central/MacCullagh Lipschitz bounds, Picard–Lindelöf actual 3-body solution existence, unconditional bootstrap Grönwall trajectory error `1000 E_gron δ_p²` with zero stay-in-tube hypothesis, `O(δ_p³)` gain error `C_E, C_h`, and certified strict positive actual orbital gain `ΔE_act ≥ (1/2) ΔE_pred > 0`, `E_act(T_orb) < 0`, `a_act(T_orb) > a`, and `Δh_act ≥ (1/2) Δh_tan > 0` for all `0 < L ≤ L_sm, L_tan`), and logs **`NEG-E23`** (Palomar Round-5 feedback endorsing Theorem 4.2 while flagging Theorem G4's parameterized round-trip loss model $P_{\mathrm{heat}} = f P_{\mathrm{circ}}$, scoped explicitly in the Abstract and Remark 6.3 `rem:G4_scope` alongside clickable Code/Data/Mathlib4/AI disclosure for Hexagon Math preprint submission; actuator-model Palomar re-submission deferred post-Hexagon). Internal `Swift++` (*Epsilon*) ledgers `INT-030` and `INT-031` are preserved in Appendix A.
