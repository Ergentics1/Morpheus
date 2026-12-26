# Duality, Kelmans Potential, and Exact Sharpness in Cycle Domination and Path-Length Extremal Graph Theory

**Author:** Ashton Wilson (Ergentics, LLC)  
**Date:** December 26, 2026  
**Edition / Release:** Edition 5 (`v1.21.0`)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**MSC 2020:** Primary `05C38`, `05C45`; Secondary `05C35`, `05C40`, `68V20`  
**Standards:** APA 7th (American Psychological Association, 2020) & **PRISMA-M v1.1** (Wilson, 2026, `10.5281/zenodo.24727553`), extending PRISMA 2020 (Page et al., 2021a, 2021b)

---

## Abstract

We present a self-contained structural, extremal, and formally verified Edition 5 monograph unifying cycle-dominating longest cycles, high-degree path-length bounds, Kelmans edge-shift dynamics, and longest-cycle intersections. Conducted under APA 7th standards and **PRISMA-M v1.1** (`120` archival records screened through `100` deduplicated and `64` full-text audits to `49` verified primary sources from `1927` to `2026`, integrated with the upstream `formal-papers` PR `#38` audit and nineteen reconciled errata `ERR-CD-01`–`ERR-CD-19` including zero-trust external-moderation triage), this monograph establishes **28 theorems** spanning classical foundations (Theorems 1–7), repaired frontier reductions for Bondy's, Jung's, Nikoghosyan's, and Smith's conjectures (Theorems 8–18), Edition 3 hypotheses $H_1$–$H_5$ (Theorems 19–23), and repaired Edition 5 results (Lemma 5.1, Theorems 24–28).

Five Edition 5 closures and refutations govern the frontier:
1. **Exact Three-Regime Tag Law (`ERR-CD-14`) & $H_6$ (Lemma 5.1, Theorem 24 — 49-Case 1-Bit Telescoping Closure of Bondy $k = 4$):** Replacing Edition 4's refuted `2s + 2` bound with the exact three-regime law ($s + 2 / s + 1 / s$, verified across `9,837` cyclic tag sequences) and proving the 49-case 1-bit telescoping potential $\phi(m) = \mathbf{1}_{m=2}$ yields exact $-e / +e$ external-degree cancellation, the zero-split floor $n \ge 5\delta - 7$ (`+5` at $k = 4$), and the sharp two-branch floor $n \ge 5\delta - 6$ (`+6` at $k = 4$, attained sharply by `[m5, m7, m7, m7]` at $\delta = 6$, refuting unconditional $5\delta - 3$; `ERR-CD-16`). This provides a self-contained elementary closure of Bondy's minimum-degree conjecture at $k = 4$ (`198 -> 176 -> 73 -> 0`) complementing Hu and Liu's (2026) all-$k$ local Jung proof (`arXiv:2612.41053`) and Mazur's (2026) public Lean 4 candidate proof, while locking exact oracle-verified $k = 4 \dots 10$ counts (`N_box = 198, 782, 2037, 4323, 8075, 13803, 22092`; $k = 5$: `260 -> 150`, $k = 6$ plateau `360`, $k = 7 \dots 10$: `-3,750` vs. Jung / `-3,400` vs. $H_1$; `ERR-CD-19`).
2. **$H_7$ (Theorem 25 — Two-Branch Jung Shifted Hyperbola with Explicit $e = d_{\mathrm{ext}}(v_2)$):** The non-split branch enforces $|C| \ge B_2(k,\delta) + k$ unconditionally for every $e \ge 0$, while the split branch yields exact margin $M_{\mathrm{Jung}}(k,q,e) = 8 - (k - 5)q - e$, closing `12` lattice points at $e = 0$ (adding `(7,3), (7,4), (9,2), (13,1)`) with sharp minimal barriers `(8,3)`, `(7,5)`, and `(14,1)`.
3. **$H_8$ (Theorem 26 & Theorem 16 — Explicit Graph Refutations & Sharp Two-Branch Master $g$-Hyperbola):** Four explicit counterexamples—$H(5,4)$ ($c = 25 = B_2 + 0 < +3$), $K_{q+4} \vee (q+5)P_4$ ($c = 5q + 20 = B_2 + 10 < +13$), `[m5, m7, m7, m7]` ($+5 < +8$), and broom trees ($e \ge 1$)—refute Edition 4's uniform `+13/+8/+3` claims (`ERR-CD-17`), while $K_{q+3} \vee (q+4)P_3$ sharpens Theorem 16's $\lambda = 4$ tree-residual surplus to `+4` (`ERR-CD-18`). The repaired two-branch bound enforces exact sharp $\lambda = 5, e = 0$ walls (`+10` trees, `+5` triangle-cacti, `0` for $g = 4$), closes `813` split-branch points at $e = 0$, and retains `+3` for $\lambda \ge 6, g = 4, d \le 5, e = 0$.
4. **$H_9$ (Theorem 27 — Unconditional Smith $t \le 3$ $P_4$-Free Closure & $V_2$ $K_3$ Cross-Counting):** Exhaustive classification of connected $P_4$-free residuals ($K_1$: $c \ge 2k$; $K_2$: $c \ge 3k$; $K_{1,m}$: sharp $c \ge 4k - 2 > 4(k-1)$; $K_3$: universal cyclic $K_3$ cross-counting $m_{\mathrm{cross}}^{(K_3)} \ge m_{\mathrm{multi}} + g_{\mathrm{sg}}$ giving $c \ge 4k$; `231/231` finite cases + `19,588/19,588` cyclic $K_3$ sequences) settles Smith's conjecture unconditionally for all $t \le 3$ and every $k \ge 2$, pushing the minimal open frontier to $P_4$ ($t = 4, k \ge 9$).
5. **$H_{10}$ (Theorem 28 — Iterated Kelmans Decay & Multi-Step Witnesses):** Exact $m$-step floor $f_m(c) = \lceil (c - 2)/2^m \rceil + 2$ (`882/882` grid checks) and explicit $(*_2)$-safe multi-step witnesses $G_8^{\mathrm{bridge}}$ (`8 -> 5`), $G_{12}^{\mathrm{dbl}}$ (`12 -> 7 -> 6 < 7`, $\tau: 114 \to 126 \to 138$, 6-petal separator $S = \{6,9\}$ universally certified at Tier $V_1$ in Mathlib4), $G_{16}^{\mathrm{dbl}}$ (`16 -> 9 -> 8`), and $G_{16}^{\mathrm{tri}}$ (`16 -> 11 -> 8 -> 6 < 8`, $\tau: 290 \to 318 \to 354 \to 378$) refute preserving $\lceil c_0/2\rceil + 1$ or $c_0/2$ across safe shifts.

---

## Scope-Stratified Six-Plane Verification (`V1/V2/V3`) & Visual Fidelity Summary

- **Canonical Monograph (`24 pp`, `%PDF-1.4`, `0` warnings, `0` overfull/underfull, `49/49` verified primary refs):** [`paper/cycle_domination_nikoghosyan.pdf`](paper/cycle_domination_nikoghosyan.pdf)
- **Ten Visually Inspected Pure-Vector `%PDF-1.4` TikZ Figures (`0` raster/SVG embeds):**
  1. `fig10_historical_roadmap_1927_2026.pdf` — Four-Era Roadmap (`1927–2026`, incl. Mazur 2026 & Hu–Liu 2026) & 3 Educational Lenses
  2. `fig9_prisma_m_funnel_and_6plane_architecture.pdf` — `PRISMA-M v1.1` Funnel (`120 -> 49`, `MQ = 6/8`) & Scope-Stratified 6-Plane Architecture
  3. `fig1_duality_and_six_regime_box.pdf` — $B_1(\lambda, \delta)$ Duality & 6-Regime Partition
  4. `fig2_extremal_sharpness_atlas.pdf` — Four-Axis Sharpness Atlas ($2K_4$, $K_2 \vee 3K_2$, $G[0\to 1]$, $K_3 \vee 5K_1$)
  5. `fig3_bondy_k4_annihilation_and_cascade.pdf` — Bondy $k = 4$ Telescoping Closure (`198 -> 176 -> 73 -> 0`) & Oracle-Locked Multi-$k$ Cascade
  6. `fig4_v2_clockwise_arc_charging_geometry.pdf` — 49-Case 1-Bit Telescoping Potential $\phi(m) = \mathbf{1}_{m=2}$ & Zero-Split vs. Two-Branch Floors
  7. `fig5_jung_shifted_hyperbola_and_barriers.pdf` — Two-Branch Jung Shifted Hyperbola $(k - 5)q \le 8$ (`e = 0`) & Explicit $e$-Margin
  8. `fig6_shifted_master_g_hyperbola_lam5_wall.pdf` — Two-Branch Shifted Master $g$-Hyperbola & Repaired $\lambda = 5, e = 0$ Sharp Walls (`+10, +5, 0`)
  9. `fig7_smith_t_le_3_closure_and_frontier.pdf` — Unconditional Smith $t \le 3$ $P_4$-Free Closure & Threshold Collapse
  10. `fig8_iterated_kelmans_decay_and_g12dbl.pdf` — Shifted $G_{12}^{\mathrm{dbl}\prime\prime}$ 6-Petal Witness & Iterated Floor $f_m(c)$
- **90 Scope-Stratified (`V1/V2/V3`) Formal Proofs (`0 sorryAx`, `0 Lean.ofReduceBool`, Zero `hlo` Shortcuts):**
  - `60/60` Choice-Free Pure Lean 4.36.0 (`lean/`, `1 []` + `59 [propext, Quot.sound]`, `0 Classical.choice`)
  - `14/14` Zero-Shortcut Universal Mathlib4 `v4.36.0` (`formalization/`, `[propext, Classical.choice, Quot.sound]`, accepted by `lake comparator` across `Lean 4.36.0 + nanoda_bin + con-ron` + Gate `F8`)
  - `16/16` LCF-Sealed `.mph` Certificates (`morpheus/proofs/cycle_domination_p19.mph`, `0 Classical.choice`, `xor=0xab5313b3e8986932`, `fnv=0x882ec840f429d019`)
- **4-Plane Combinatorial & Exact-Integer Correspondence (`0`-bit drift):** Rust Ed. 2024 (`rust/`), Freestanding ISO C++20 (`cpp/`, `g++ ASan+UBSan` = `clang++`), Pure Java 21 (`java/`), and Pure Python 3.12 (`code/`) agree bit-for-bit across `128` graphs, `E1`–`E10` (`58,800` cyclic masks, `9,837` tag sequences, `19,588` $K_3$ sequences, Hu–Liu Theorem 1.8 bank, exact-DP refutations), and `20/20` traps (`T1`–`T20`): `SEAM_P19=0x9281c8cc5c5ce989`, `SEAM_P19_ED4=0x852284b9599ac351`, `SEAM_P19_ED5=0x2060bab0d7700dd0`.

See [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) for the complete `PRISMA-M v1.1` (`M1`–`M27` + Section 7 External Moderation Triage `MC-1`–`MC-5`, `MQ = 6/8`) checklist, `ERR-CD-01`–`ERR-CD-19` errata ledger, verbatim Edition 3 cleanroom intake SHA-256 hashes, and scope-stratified governing-equation derivation audit matrix.
