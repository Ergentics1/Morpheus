# Duality, Kelmans Potential, and Exact Sharpness in Cycle Domination and Path-Length Extremal Graph Theory

**Author:** Ashton Wilson (Ergentics, LLC)  
**Date:** December 25, 2026  
**Edition / Release:** Edition 4 (`v1.19.0`)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**MSC 2020:** Primary `05C38`, `05C45`; Secondary `05C35`, `05C40`, `68V20`  
**Standards:** APA 7th (American Psychological Association, 2020) & **PRISMA-M v1.0** (Wilson, 2026, `10.5281/zenodo.24727553`), extending PRISMA 2020 (Page et al., 2021a, 2021b)

---

## Abstract

We present a self-contained structural, extremal, and formally verified monograph unifying cycle-dominating longest cycles, high-degree path-length bounds, Kelmans edge-shift dynamics, and longest-cycle intersections. Conducted under APA 7th reporting standards and **PRISMA-M v1.0** (`118` archival records screened through `98` deduplicated and `62` full-text audits to `47` verified primary sources from `1927` to `2026`, integrated with the upstream `formal-papers` PR `#38` audit and thirteen reconciled errata `ERR-CD-01`–`ERR-CD-13`), this Edition 4 synthesis establishes **28 theorems** spanning classical foundations (Theorems 1–7), frontier reductions for Bondy's, Jung's, Nikoghosyan's, and Smith's conjectures (Theorems 8–18), Edition 3 hypotheses $H_1$–$H_5$ (Theorems 19–23), and five new falsifiable Edition 4 hypotheses $H_6$–$H_{10}$ (Theorems 24–28).

Five Edition 4 breakthroughs sharpen the frontier:
1. **$H_6$ (Theorem 24 — Clockwise $v_2$-Charging & Complete Bondy $k = 4$ Dirac Annihilation):** Universal $v_2$-charging forces $n \ge 5\delta - 2k + 5$ (gaining $\delta - k - 1$ over $H_1$). At $k = 4$, $5\delta - 3 = (B_1(4,\delta) - 2) + 9$ yields an exact `+9` uniform contradiction annihilating all surviving $k = 4$ Dirac pairs (`198 -> 176 -> 73 -> 0`), slashes $k = 5$ (`259 -> 150`) and $k = 7\dots 10$ (`-3,400` pairs), corrects $N_{\mathrm{box}}(6) = 2{,}037$ (`ERR-CD-13`), and proves an exact zero-gain plateau at $k = 6$ (`360`).
2. **$H_7$ (Theorem 25 — Jung Shifted Hyperbola):** Exact margin $M_{\mathrm{Jung}}(k,q) = 8 - (k - 5)q$ expands unconditional Jung closure from `8` to `12` lattice points (adding `(7,3), (7,4), (9,2), (13,1)`) and isolates minimal barriers `(8,3)` (`39 < 40`), `(7,5)` (`47 < 49`), and `(14,1)` (`41 < 42`).
3. **$H_8$ (Theorem 26 — Shifted Master $g$-Hyperbola & $\lambda = 5$ Wall):** Exact surplus $S_g(\lambda, d) = 5(\lambda - g) - 2 - (\lambda - 5)d$ closes `813` grid points and shatters Edition 3's `(5, 8)` triangle-cactus boundary tie into uniform $\lambda = 5$ walls of `+13` (trees), `+8` (triangle-cacti), and `+3` ($g = 4$) for all $d = q - r \ge 0$, plus uniform `+3` surplus for $g = 4, d \le 5$.
4. **$H_9$ (Theorem 27 — Unconditional Smith $t \le 3$ $P_4$-Free Closure):** Exhaustive classification of connected $P_4$-free residuals ($K_1$: $c \ge 2k$; $K_2$: $c \ge 3k$; $K_{1,m}$: sharp $c \ge 4k - 2 > 4(k-1)$; $K_3$: $c \ge 4k$; `231/231` finite cases) settles Smith's conjecture $|V(C_1) \cap V(C_2)| \ge k$ unconditionally for all $t \le 3$ and every $k \ge 2$, pushing the minimal open frontier to $P_4$ ($t = 4, k \ge 9$).
5. **$H_{10}$ (Theorem 28 — Iterated Kelmans Decay & Multi-Step Witnesses):** Exact $m$-step floor $f_m(c) = \lceil (c - 2)/2^m \rceil + 2$ (`882/882` grid checks) and explicit $(*_2)$-safe multi-step witnesses $G_8^{\mathrm{bridge}}$ (`8 -> 5`), $G_{12}^{\mathrm{dbl}}$ (`12 -> 7 -> 6 < 7`, $\tau: 114 \to 126 \to 138$, 6-petal separator $S = \{6,9\}$ universally certified in Mathlib4), $G_{16}^{\mathrm{dbl}}$ (`16 -> 9 -> 8`), and $G_{16}^{\mathrm{tri}}$ (`16 -> 11 -> 8 -> 6 < 8`, $\tau: 290 \to 318 \to 354 \to 378$) refute preserving $\lceil c_0/2\rceil + 1$ or $c_0/2$ across safe shifts.

---

## Six-Plane Verification & Visual Fidelity Summary

- **Canonical Monograph (`22 pp`, `%PDF-1.4`, `0` warnings, `0` overfull/underfull, `47/47` verified primary refs):** [`paper/cycle_domination_nikoghosyan.pdf`](paper/cycle_domination_nikoghosyan.pdf)
- **Ten Visually Inspected Pure-Vector `%PDF-1.4` TikZ Figures (`0` raster/SVG embeds):**
  1. `fig10_historical_roadmap_1927_2026.pdf` — Four-Era Roadmap (`1927–2026`) & 3 Educational Lenses
  2. `fig9_prisma_m_funnel_and_6plane_architecture.pdf` — `PRISMA-M v1.0` Funnel (`118 -> 47`) & 6-Plane Architecture
  3. `fig1_duality_and_six_regime_box.pdf` — $B_1(\lambda, \delta)$ Duality & 6-Regime Partition
  4. `fig2_extremal_sharpness_atlas.pdf` — Four-Axis Sharpness Atlas ($2K_4$, $K_2 \vee 3K_2$, $G[0\to 1]$, $K_3 \vee 5K_1$)
  5. `fig3_bondy_k4_annihilation_and_cascade.pdf` — Bondy $k = 4$ Annihilation (`198 -> 176 -> 73 -> 0`) & Multi-$k$ Cascade
  6. `fig4_v2_clockwise_arc_charging_geometry.pdf` — Clockwise $v_2$-Charging Geometry & `2,000`-Trial Audit
  7. `fig5_jung_shifted_hyperbola_and_barriers.pdf` — Jung Shifted Hyperbola $(k - 5)q \le 8$ & Minimal Barriers
  8. `fig6_shifted_master_g_hyperbola_lam5_wall.pdf` — Shifted Master $g$-Hyperbola & $\lambda = 5$ Wall
  9. `fig7_smith_t_le_3_closure_and_frontier.pdf` — Unconditional Smith $t \le 3$ $P_4$-Free Closure & Threshold Collapse
  10. `fig8_iterated_kelmans_decay_and_g12dbl.pdf` — Shifted $G_{12}^{\mathrm{dbl}\prime\prime}$ 6-Petal Witness & Iterated Floor $f_m(c)$
- **83 Formal Proofs (`0 sorryAx`, `0 Lean.ofReduceBool`):**
  - `53/53` Choice-Free Pure Lean 4.36.0 (`lean/`, `[propext, Quot.sound]` / `[]`)
  - `14/14` Universal Mathlib4 `v4.36.0` (`formalization/`, `[propext, Classical.choice, Quot.sound]`, accepted by `lake comparator` across `Lean 4.36.0 + nanoda_bin + con-ron` + Gate `F8`)
  - `16/16` LCF-Sealed `.mph` Certificates (`morpheus/proofs/cycle_domination_p19.mph`, `0 Classical.choice`)
- **4-Plane Combinatorial & Exact-Integer Correspondence (`0`-bit drift):** Rust Ed. 2024 (`rust/`), Freestanding ISO C++20 (`cpp/`, `g++ ASan+UBSan` = `clang++`), Pure Java 21 (`java/`), and Pure Python 3.12 (`code/`) agree bit-for-bit (`SEAM_P19=0x9281c8cc5c5ce989`, `SEAM_P19_ED4=0x852284b9599ac351`, `16/16` traps `T1`–`T16`).

See [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md) for the complete `PRISMA-M v1.0` (`M1`–`M27`) checklist, `ERR-CD-01`–`ERR-CD-13` errata ledger, verbatim Edition 3 cleanroom intake SHA-256 hashes, and governing-equation derivation audit matrix.
