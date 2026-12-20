# AUDIT_INTAKE.md — Cross-Domain Horizon Meta-Analysis & Retrospective (`Paper #18`, `v1.13.1`)

Independent **PRISMA 2020** systematic review ledger, **Governing-Equation** first-principles derivation audit matrix, and 24-item equation-level discrepancy catalog (`D01`–`D24`) for `papers/horizon_dynamics_meta_analysis/` (`horizon-dynamics-meta-analysis`).

---

## 1. PRISMA 2020 Four-Stage Systematic Literature & Cohort Synthesis

Following the **PRISMA 2020** statement (Page et al., 2021) together with inverse-variance heterogeneity theory (Cochran, 1954; DerSimonian & Laird, 1986; Higgins & Thompson, 2002; Viechtbauer, 2005; Borenstein et al., 2021), both primary domain sources and the internal three-monograph governing-equation corpus were audited through four explicit stages:

| PRISMA 2020 Stage | Primary Literature Records | Governing-Equation Sub-Models & Audit Claims | Exclusion / Filtering Criteria & Scope Disposition |
| :--- | :--- | :--- | :--- |
| **1. Identification** | `118` candidate records across Hopf/Beltrami mechanics, triaxial small-body & CRTBP dynamics, modular nuclearity / Weyl asymptotics, and statistical meta-analysis (`1843–2026`) | `42` candidate sub-models and `38` historical audit items across `hexagon:2612.00613v1`, `hexagon:2612.02569`, and `hexagon:2612.04789` | Deduplicated `21` overlapping survey/preprint records and `5` purely formatting/packaging errata (`NEG-E11`–`NEG-E23`) outside mathematical modelling scope |
| **2. Screening** | `97` deduplicated primary records screened by title, abstract, governing equations, and mathematical scope | `29` distinct physical/asymptotic sub-models and `33` technical audit notes screened for explicit governing-equation scope | Excluded `22` purely descriptive mission-news notes, `6` redundant dimensional rescalings, and `9` unit-convention or bibliographic-date notes lacking equation error |
| **3. Eligibility** | `75` full-text records evaluated for first-principles governing equations, explicit error bounds, and 2020–2026 contemporary calibration | `23` candidate governing systems and `24` equation-level discrepancies (`D01`–`D24`) tested for dimensionless log10 accuracy-gain measurability and independent ODE/quadrature/algebraic oracle replay | Excluded `15` background references superseded by primary theorems/mission datasets and consolidated `5` corollary sub-checks into their parent governing ODE/PDE systems |
| **4. Included** | **`60` curated primary references** (`1843–2026`, including `22` contemporary `2020–2026` sources and foundational meta-analysis literature, `60/60` primary-source verified) | **`18` balanced governing-equation systems (`S01`–`S18`: `6` mechanisms `x` `3` domains)** and **`24` cataloged equation-level discrepancies (`D01`–`D24`: `4` per mechanism, `8` per domain)** | 100% independently recomputed in Zero-Crate Rust Ed. 2024 and Freestanding C++20 `<cfenv>`, with `12/12` universal closed-form theorems proved in Pure Lean 4.36.0 (`[propext, Quot.sound]`, `0 Classical.choice`) |

---

## 2. Governing-Equation First-Principles Derivation Audit Matrix (`18/18` Systems)

Every included study (`S01`–`S18`) is audited directly at the **Governing-Equation** level (`I27` / `NEG-E29`) rather than via arithmetic identity checking over pre-baked constants:

| Study ID | Domain | Mechanism Stratum | First-Principles Governing-Equation & Independent Oracle | Weight `w_i` | Gain `y_i` | Audit Verdict & Lean 4 / Rust / C++20 Lock |
| :--- | :--- | :--- | :--- | :---: | :---: | :--- |
| `S01` | Domain I | `M1` Coordinate/Chain Jacobians | $S^3 \to S^2$ Hopf coordinate map $x = 1 - 2y$, $q^2 = 4y(1-y)$, $\mathcal{R}_0(y) = \frac{4y(1-y)}{(1-2y)^2} = \tan^2\theta$ | `12` | `4.25` | **VERIFIED** (`Theorem 1`; Rust residual `< 1e-15`) |
| `S02` | Domain I | `M2` Multipole/Tensor Symmetries | 4-body barycentric recoil inertia $I_{\mathrm{com}}/I_0 = \frac{12 - 16d + 7d^2}{12}$ & post-jam tension $\frac{36(4-d)}{(12 - 16d + 7d^2)^2}$ vs Cartesian particle sum | `15` | `3.85` | **VERIFIED** (`Theorem 5`; Rust/C++20 `<cfenv>` `< 1e-14`) |
| `S03` | Domain I | `M3` Equilibrium Shift & Symplecticity | 42-ODE coupled rotating Hamiltonian & $6\times 6$ variational STM $\dot{\Phi} = A(t)\Phi$, $\det\Phi(T) = 1$, $A^\top\Omega + \Omega A = 0$ | `10` | `5.10` | **VERIFIED** (`Theorem 5`; 42-ODE RK4 $|\det\Phi - 1| < 1e-11`) |
| `S04` | Domain I | `M4` Subtractive Cancellation Cliffs | Near-Clifford $y = \frac{1}{2} - \delta$ rational coframe factorization $\frac{4\delta^2}{1 - 4\delta^2}$ vs trigonometric subtraction | `16` | `7.40` | **VERIFIED** (`Theorem 1` & `Theorem 7`; `< 1e-8` at $\delta = 10^{-7}$) |
| `S05` | Domain I | `M5` Monotonicity & Sharp Barriers | Keplerian work integral $\int_0^\pi \frac{3}{2}e(1+e\cos f)^2\sin f\,df = 3e+e^3$, SOS cubic $2q'_{G4}(e)=3(2e-1)^2+9\ge 9$, floor $>9.32$ | `16` | `3.15` | **VERIFIED** (`Theorem 2`; 2048-panel Simpson `< 5e-13`, C++20 bracket) |
| `S06` | Domain I | `M6` Ensemble & Boundary Bridges | Clifford-torus Jacobi–Beltrami PDE $y(1-y)F_m'' - y F_m' + m^2 F_m = 0$ & Hodge coframe system $\forall m \ge 1$ | `14` | `2.35` | **VERIFIED** (`Theorem 6`; universal `ℤ[y]` proof + `m=1..4` ODE `< 1e-12`) |
| `S07` | Domain II | `M1` Coordinate/Chain Jacobians | Bennu TAG quadratic-drag braking ODE $v\,dv/dz = -a_{\mathrm{eff}} - k v^2 \implies dq/dz = -2a_{\mathrm{eff}} - 2kq \implies z_{\mathrm{stop}}\frac{\ln(1+2\chi)}{2\chi}$ | `16` | `4.60` | **CORRECTED & VERIFIED** (`Theorem 6`; $z_{\mathrm{stop}}=0.802\text{ m}, \chi=10.8845$, RK4 = `11.51 cm` at `600 kg/m³`) |
| `S08` | Domain II | `M2` Multipole/Tensor Symmetries | Bennu degree-2 spherical harmonic $P_2(0) = -1/2 \implies 3C_{22} + J_2/2 = +0.02615$ reinforcement & $\nabla^2 U_2 = 0$ | `20` | `4.10` | **CORRECTED & VERIFIED** (`Theorem 3`; analytical Hessian `< 1e-15`) |
| `S09` | Domain II | `M3` Equilibrium Shift & Symplecticity | Didymos–Dimorphos shifted $L_2^{\mathrm{ext}}$ root $F_x(x_{L_2}^{\mathrm{ext}})=0$, $\Delta x_{\mathrm{eq}}=(F_{20}/K_0)\epsilon^2$, $U_{xx}+U_{yy}+U_{zz}=2$ | `18` | `5.35` | **CORRECTED & VERIFIED** (`Theorem 4`; Newton residual `< 1e-15`) |
| `S10` | Domain II | `M4` Subtractive Cancellation Cliffs | Gravitational dipole second-difference cliff $\varepsilon_{\mathrm{mach}}^{-1/3}$ vs analytical MacCullagh Hessian | `17` | `7.75` | **VERIFIED** (`Theorem 7`; second-difference scaling `< 1e-6`) |
| `S11` | Domain II | `M5` Monotonicity & Sharp Barriers | Planar $L_4$ Routh critical boundary $\mu_R = \frac{1}{2}(1-\sqrt{23/27})$ & spring-stabilized $4k_s^2$ Coriolis cancellation | `12` | `2.95` | **VERIFIED** (`Theorem 5`; C++20 `<cfenv>` & Rust `< 1e-14`) |
| `S12` | Domain II | `M6` Ensemble & Boundary Bridges | Outward-rounded regolith density sensitivity across $\rho \in \{500, 600, 700, 1190\}\text{ kg/m}^3$ (`13.05, 11.51, 10.34, 7.04 cm`) | `13` | `2.15` | **VERIFIED** (`S12` RK4 vs closed form `< 1e-11`, C++20 `<cfenv>`) |
| `S13` | Domain III | `M1` Coordinate/Chain Jacobians | Odd-sphere & lens-space Weyl volume-to-surface exponent shift $(D - r)/r = D/r - 1$ | `14` | `4.40` | **VERIFIED** (`Theorem 8`; exact constructive `QVal` proof) |
| `S14` | Domain III | `M2` Multipole/Tensor Symmetries | $\mathbb{Z}_p$ lens-space $L(p; w_1,\dots,w_n)$ Molien–Weyl sector partition $\sum_{r=0}^{p-1} N_r(L) = \binom{L+n-1}{n-1}$ | `15` | `3.95` | **VERIFIED** (`Theorem 8`; universal `p > 0` proof + `p=7` lattice) |
| `S15` | Domain III | `M3` Equilibrium Shift & Symplecticity | Non-commutative directed tuft resolvent $S = (I+T)^{-1}-I = -TR = -RT$ & $r \ge 4$ cycle dilution | `12` | `5.05` | **VERIFIED** (`Theorem 8`; non-normal $4\times 4$ matrix `< 1e-15`) |
| `S16` | Domain III | `M4` Subtractive Cancellation Cliffs | Null-cone $O(s^{-3})$ Bernoulli $B_2$ cancellation to $-\frac{\pi}{2}+\frac{1}{2s}$ (`f64` collapse vs `Dd106`) & pairwise Cochran $Q$ | `17` | `7.90` | **VERIFIED** (`Theorem 7` & `Theorem 10`; `Dd106` `< 1e-14` at $s=10^{14}$) |
| `S17` | Domain III | `M5` Monotonicity & Sharp Barriers | Pell $1+\sqrt{2}$ continued-fraction contraction $p_k^2 - 2q_k^2 = (-1)^k$ ($2^k \le p_k+q_k$) & derangements $!n \ge 1$ | `12` | `3.10` | **VERIFIED** (`Theorem 7` & `Theorem 8`; inductive proof + `k=1..16`) |
| `S18` | Domain III | `M6` Ensemble & Boundary Bridges | 4D Schwarzschild Hagedorn dictionary ($\alpha = 257/90$), boundary $\sum_{n<N}\frac{1}{(n+1)(n+2)}=\frac{N}{N+1}<1$, & $(\alpha+2)^{-1/2}=\sqrt{90/437}$ | `18` | `2.45` | **VERIFIED** (`Theorem 9`; Simpson Beta quadrature `< 1e-10` + `<cfenv>`) |

---

## 3. Empirical 24-Item Discrepancy Catalog (`D01`–`D24`) & Meta-Analytic Synthesis

1. **Self-Contained 24-Discrepancy Catalog (`Table 4` of Manuscript, `NEG-E29` & `NEG-E31`):**
   - Balanced `8 + 8 + 8 = 24` across Domains I–III and `4 + 4 + 4 + 4 + 4 + 4 = 24` across Mechanisms `M1`–`M6` (`9` additional historical unit-convention / bibliographic-date notes excluded at PRISMA Stage 2 Screening alongside `5` packaging items).
   - Half (`12 / 24`, `D01`–`D12`, `2` per mechanism) are **pre-derivation governing-equation discrepancies** (`0 / 12` caught by downstream scalar evaluation on reduced formulas, `12 / 12` caught by governing-equation verification), and half (`12 / 24`, `D13`–`D24`, `2` per mechanism) are **post-derivation algebraic, asymptotic, or floating-point discrepancies** (`12 / 12` caught by both; overall empirical recall `12 / 24 = 50.0%` vs `24 / 24 = 100.0%`).
2. **DerSimonian–Laird, Two-Regime Shifted Cochran $Q$, & Stratified ANOVA Meta-Analysis (`Theorems 10–12`):**
   - Unstratified (`k = 18`, `W = 267`, `C = 67208/267 = 251.715356`): $\hat{\mu}_{\mathrm{FE}} = 4.514981$, $Q_{\mathrm{total}} = \frac{44{,}834{,}911}{53{,}400} = 839.605075$ ($\mathrm{df} = 17$), $\hat{\tau}_{\mathrm{DL}}^2 = 3.267997$, $I^2 = 97.9752\%$, $\hat{\mu}_{\mathrm{RE}} = 4.437689 \pm 0.430603$.
   - Shifted Cochran $Q$ at $c = 2^{30}$: exact rational / integer-centi pairwise evaluation has `0` error; stored `53`-bit non-dyadic $\mathrm{fl}(y_g + 2^{30})$ pairwise evaluation gives `839.60508586` (linear storage-quantization error `1.304e-8`, summation rounding `< 3e-13`), whereas single-pass collapses to `0.0` (`100%` error).
   - Domain stratification (`I` vs `II` vs `III`): $Q_{\mathrm{between,dom}} = 4.045781$ (**`0.4819%`** of $Q_{\mathrm{total}}$), $Q_{\mathrm{within,dom}} = 835.559294$ (`99.5181%`).
   - Mechanism stratification (`M1`–`M6`): $Q_{\mathrm{between,mech}} = 834.284764$ (**`99.3663%`** of $Q_{\mathrm{total}}$), collapsing within-mechanism heterogeneity to $Q_{\mathrm{within,mech}} = 5.320311 < \mathrm{df}_{\mathrm{within}} = 12$ ($I_{\mathrm{within,mech}}^2 = 0\%$, permutation exceedance `0 / 1,600`, $p < 6.25 \times 10^{-4}$).
   - **Cross-Plane Seam Parity (`0`-bit drift):** `SEAM_P18 trials=1600 p_exceed=0 xor=0xa72ccd32947d1178 fnv=0x604d725ffe0a046d` verified identically across Zero-Crate Rust Ed. 2024 and dual-compiler (`g++`/`clang++` + `ASan+UBSan`) Freestanding C++20.
