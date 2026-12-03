# Uniform Triadic Wreath Products, the Nauru Graph, and Dual-Prime $D = 6$ Arithmeticity

**Author:** Ergentics · **Date:** December 2026 · **Series:** Morpheus Paper #08 (`PC-II`, sequel to [*Prime Cadences*](../../prime_cadences_paper.md)) · **Edition:** `v1.6.0` (Mathlib4 `v4.36.0` + 3-Kernel Palomar Formalization Companion & `POLICY.md §5.7` Editorial Polish)  
**Canonical PDF:** [`paper/triadic_wreath_nauru.pdf`](paper/triadic_wreath_nauru.pdf) (22 pp, 0 LaTeX warnings/hboxes) · **arXiv Bundle:** [`arxiv/triadic-wreath-nauru-arxiv.tar.gz`](arxiv/triadic-wreath-nauru-arxiv.tar.gz) (8 members, neutral `0/0`) · **Mathlib4 Companion:** [`formalization/`](formalization/) (`65` theorems, `48`-theorem 3-kernel Palomar `Challenge`/`Solution`, [`FORMALIZATION_LEDGER.md`](../../FORMALIZATION_LEDGER.md))

> **Abstract.** We resolve the relationship between Lewin's melodic $T/I$ group, the neo-Riemannian $PLR$ group, and Hook's wreath product $\mathrm{UTT} = \mathbb{Z}_{12} \wr \mathbb{Z}_2$ of order $288$, and establish a shared-discriminant $D = 6$ dual-prime arithmetic mirror linking $2$-adic and $3$-adic Mumford curves. First, $\langle T, PLR\rangle \cong (\mathbb{Z}_{12} \times D_{12})/\mathbb{Z}_2$ is the index-$2$ even-parity subgroup of $\mathrm{UTT}$, whereas Crans–Fiore–Satyendra duality fuses $T/I$ and $PLR$ into $(D_{12} \times D_{12})/\mathbb{Z}_2 \not\cong \mathrm{UTT}$, and the normalizer tower bifurcates at order $1{,}152$ between $N_{\mathrm{Sym}(24)}(T)$ and Hook's $D_{12} \wr \mathbb{Z}_2$. Second, an exhaustive census of all $24$ simply transitive subgroups of $\mathrm{UTT}$ proves $PLR$ is unique for $3$-involution Coxeter triples, while Galois twists yield the Nauru graph $Y = \mathrm{GP}(12,5)$, isomorphic to the Eisenstein honeycomb $\{6,3\}_{(2,2)}$ with $+30.90\%$ spectral-gap gain over the Tonnetz.
>
> Third, $Y$ overturns every $2$-adic obstruction of the Tonnetz: its Ihara zeta function realizes all five $\mathbb{F}_2$ elliptic isogeny classes, its Raynaud component group is $5$-smooth of order $162{,}000{,}000$, its divisorial gonality is $6$, and Lamé-type uniformizations yield rational arithmetic curves precisely at Fricke–Vogt traces $x \in \{\frac{1}{2}, \frac{3}{2}, \frac{5}{2}\}$ in $B_3 = (-3,-1)_{\mathbb{Q}}$ and $B_5 = (-3,-5)_{\mathbb{Q}}$ — one congruence Shimura curve of level $3\mathfrak{P}_5$ and two non-congruence $V_4$-covers, with zero Borel realizations. Swapping primes in $D = 6$ to the Hurwitz algebra $B_2 = (-1,-1)_{\mathbb{Q}}$ resolves the $4$-regular dicyclic companion $Z$ (gonality $8$, non-congruence cyclic $C_3$-cover of $K_{4,4}$, zero $3$-adic Borel realizations), independently verified in Python, Rust, Lean 4, and Mathlib4.

---

## 1. Introduction

Paper #01 ([*Prime Cadences*](../../prime_cadences_paper.md)) analyzed the $3$-regular neo-Riemannian Tonnetz $X = \mathrm{Cay}(D_{12}, \{P, L, R\})$, culminating in three sharp $2$-adic obstructions in Section 7: (i) an irreducible octic factor $(1+4u^2+9u^4+16u^6+16u^8)^2$ over $\mathbb{F}_2$ demanding genus $\ge 5$; (ii) the exotic prime $23$ inside the Néron component group $|K(X)| = 156{,}008{,}448 = 2^{15}\cdot 3^2\cdot 23^2$; and (iii) non-arithmeticity ($\tau(\gamma_0) = 7225/256 > 4$) barring $C_X$ from every torsion-free arithmetic uniformization and every Borel-level Shimura curve $X_0^D(N)$ over $\mathbb{Q}$.

This sequel resolves whether Lewin's melodic $T/I$ group and the $PLR$ harmonic group fuse into Hook's Uniform Triadic Transformation wreath product $\mathrm{UTT} = \mathbb{Z}_{12} \wr \mathbb{Z}_2$, classifies all $24$ simply transitive order-$24$ subgroups of $\mathrm{UTT}$, recovers the **Nauru graph $Y = \mathrm{GP}(12,5)$** as the Eisenstein honeycomb $\{6,3\}_{(2,2)}$ with $+30.90\%$ spectral-gap gain, classifies all rational arithmetic $2$-adic Lamé curves ($x \in \{\frac12, \frac32, \frac52\}$) across all primes (`NEG-M23`), establishes the intrinsic compact $\mathrm{SU}(2)$ Wilson-loop action $S_W(w) = 1 - \frac12\sqrt{\tau(w)}$, and closes the $3$-adic arithmeticity and exact tropical invariants ($\operatorname{gon}(Z)=8$, kernel-checked SNF) of $\mathrm{Dic}_6$ via the **shared-discriminant $D = 6$ dual-prime mirror** in Hurwitz $B_2 = (-1,-1)_{\mathbb{Q}}$ (incorporating Ergentics Monograph IV Act XXIV with reconciled Hurwitz $w_4$ third factor $b t_y$, `NEG-M20`–`NEG-M23`).

---

## 2. Fusion of Lewin $T/I$ and $PLR$ — But Not into Hook's Wreath Product

Label the $24$ major and minor triads as $(r, +) = \{r, r+4, r+7\}$ and $(r, -) = \{r, r+3, r+7\}$ ($r \in \mathbb{Z}_{12}$). Hook's $\mathrm{UTT} = \mathbb{Z}_{12} \wr \mathbb{Z}_2$ (order $288$) acts by $\langle +, t^+, t^-\rangle(r, \pm) = (r + t^\pm, \pm)$ and $\langle -, t^+, t^-\rangle(r, \pm) = (r + t^\pm, \mp)$, containing $T_1 = \langle +, 1, 1\rangle$, $P = \langle -, 0, 0\rangle$, $L = \langle -, 4, 8\rangle$, and $R = \langle -, 9, 3\rangle$, whereas Lewin's inversion $I_0(x) = -x \pmod{12}$ acts by $I_0(r, \pm) = (5 - r, \mp)$.

- **Theorem 2.1 (`NEG-M16` — Even-parity obstruction):** The parity map $\varepsilon(\langle\sigma, t^+, t^-\rangle) = (t^+ + t^-) \bmod 2$ is a surjective homomorphism $\mathrm{UTT} \to \mathbb{Z}_2$ (Lean 4 Theorem 1). Every generator of $\langle T, PLR\rangle$ lies in $\ker(\varepsilon)$, so $\langle T, PLR\rangle = \ker(\varepsilon) \cong (\mathbb{Z}_{12}\times D_{12})/\mathbb{Z}_2$ has order **$144$**, commutator subgroup $[PLR, PLR] = \langle (LR)^2\rangle \cong \mathbb{Z}_6$ (order **$6$**), abelianization order **$24$**, and misses odd-parity elements such as Hook's order-$24$ Hamiltonian cycle $Q = \langle -, 1, 0\rangle$ (Lean 4 Theorem 2).
- **Theorem 2.2 (`NEG-M15`, `NEG-M19` — Fusion into $(D_{12}\times D_{12})/\mathbb{Z}_2$, Crans–Fiore–Satyendra duality, and the order-$1{,}152$ bifurcation):** By Crans–Fiore–Satyendra duality, $T/I$ and $PLR$ are mutual centralizers in $\mathrm{Sym}(24)$ ($C_{\mathrm{Sym}(24)}(T/I) = PLR$, $C_{\mathrm{Sym}(24)}(PLR) = T/I$) sharing only $\{e, T_6 = (LR)^6\}$ (Lean 4 Theorem 21), so they **do** fuse into $\langle T/I, PLR\rangle \cong (D_{12}\times D_{12})/\mathbb{Z}_2$ of order $24 \cdot 24 / 2 = 288$ — **but not into $\mathrm{UTT}$**. Instead, $I_0 \notin \mathrm{UTT}$ (Lean 4 Theorem 3) normalizes $\mathrm{UTT}$ via $I_0 \langle\sigma, t^+, t^-\rangle I_0^{-1} = \langle\sigma, -t^-, -t^+\rangle$ (Lean 4 Theorem 4), generating $\mathrm{UTT} \rtimes \langle I_0\rangle$ (order $576$), above which the lattice bifurcates into **two distinct, non-isomorphic** index-$2$ extensions of order $1{,}152$:
  - the full normalizer $N_{\mathrm{Sym}(24)}(T) = N_{\mathrm{Sym}(24)}(\mathrm{UTT}) = \mathrm{UTT}\rtimes\mathbb{Z}_{12}^\times$ (adjoining $M_5, M_7$; normalizes $\mathrm{UTT}$);
  - Hook's quasi-uniform wreath product $Q\mathrm{UTT} \cong D_{12}\wr\mathbb{Z}_2$ (adjoining mode-local major inversion $I_{\mathrm{maj}}$; does **not** normalize $\mathrm{UTT}$, Lean 4 Theorem 22).
  Their exact intersection is $\mathrm{UTT}\rtimes\langle I_0\rangle$ ($576$) and their join has order $2{,}304$ (index $2$ in $\mathrm{Aff}(\mathbb{Z}_{12})\wr\mathbb{Z}_2$, order $4{,}608$):

| Group | Order | $\|Z(G)\|$ | Involutions | Order-$24$ elems | $\|[G,G]\|$ / $\|G^{\mathrm{ab}}\|$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $\langle T, PLR\rangle \cong (\mathbb{Z}_{12}\times D_{12})/\mathbb{Z}_2$ | $144$ | $12$ | $15$ | $0$ | $6$ / $24$ |
| $\mathrm{UTT} = \mathbb{Z}_{12}\wr\mathbb{Z}_2$ | $288$ | $12$ | $15$ | $48$ | $12$ / $24$ |
| $\langle T/I, PLR\rangle \cong (D_{12}\times D_{12})/\mathbb{Z}_2$ | $288$ | $2$ | $99$ | $0$ (max $12$) | $18$ / $16$ |
| $\mathrm{UTT}\rtimes\langle I_0\rangle$ | $576$ | $2$ | $171$ | $96$ | $72$ / $8$ |
| $N_{\mathrm{Sym}(24)}(T) = N_{\mathrm{Sym}(24)}(\mathrm{UTT})$ | $1{,}152$ | $2$ | $247$ | $192$ | $72$ / $16$ |
| Hook $Q\mathrm{UTT} \cong D_{12}\wr\mathbb{Z}_2$ | $1{,}152$ | $2$ | $219$ | $96$ | $144$ / $8$ |

---

## 3. Exhaustive 24-Subgroup UTT Census and the Nauru Graph

Any simply transitive order-$24$ subgroup $H \le \mathrm{UTT}$ has mode-preserving subgroup $H_+ = \{\langle +, r, ur\rangle : r \in \mathbb{Z}_{12}\}$ for a unique unit $u \in \mathbb{Z}_{12}^\times = \{1, 5, 7, 11\}$, extended by $g_0 = \langle -, 0, b\rangle$ with $(u - 1)b \equiv 0 \pmod{12}$.

**Theorem 3.1 (Complete 24-subgroup census):** All $24$ simply transitive subgroups partition into $8$ isomorphism classes:

| $u$ | Class | Count | Inv. | Coxeter triples (Ram.) | Mixed cubic (Ram.) | Best $\lambda_{\mathrm{nt}}$ |
| :---: | :--- | :---: | :---: | :---: | :---: | :--- |
| $1$ | $\mathbb{Z}_{12}\times\mathbb{Z}_2$ | $6$ | $3$ | $0$ ($0$) | $8$ ($8$) | $1 + \sqrt{3} \approx 2.732$ |
| $1$ | $\mathbb{Z}_{24}$ | $6$ | $1$ | $0$ ($0$) | $4$ ($0$) | $1 + 2\cos(\pi/12) \approx 2.932$ |
| $5$ | $S_3 \times \mathbb{Z}_4$ | $2$ | $7$ | $0$ ($0$) | $24$ ($24$) | **$2.000$ (Nauru)** |
| $5$ | $\mathbb{Z}_3 \rtimes \mathbb{Z}_8$ | $2$ | $1$ | $0$ ($0$) | $0$ ($0$) | — |
| $7$ | $\mathbb{Z}_3 \times D_4$ | $3$ | $5$ | $0$ ($0$) | $16$ ($16$) | **$2.000$ (Nauru)** |
| $7$ | $\mathbb{Z}_3 \times Q_8$ | $3$ | $1$ | $0$ ($0$) | $0$ ($0$) | — |
| $11$ | $D_{12}$ ($PLR$) | $1$ | $13$ | **$192$ ($168$)** | $24$ ($24$) | $\sqrt{5} \approx 2.236$ (Tonnetz) |
| $11$ | $\mathrm{Dic}_6$ | $1$ | $1$ | $0$ ($0$) | $0$ ($0$) | — ($4$-reg. $T_4$ twin) |

- $PLR \cong D_{12}$ is the **unique** simply transitive $\mathrm{UTT}$ subgroup admitting $3$-involution Coxeter triples ($168$ bipartite Ramanujan; $24$ non-bipartite using $\langle +,6,6\rangle$ fail at $1 + 2\cos(\pi/12) > 2\sqrt{2}$).
- The split $M_5$ ($S_3\times\mathbb{Z}_4$) and $M_7$ ($\mathbb{Z}_3\times D_4$) twists with $S_{\mathrm{Nauru}} = \{\langle -,6,6\rangle, \langle +,1,5\rangle, \langle +,11,7\rangle\}$ realize the **Nauru graph $Y = \mathrm{GP}(12, 5)$** under $u_r = (r,+)$, $v_r = (r+6,-)$, with sharper Ramanujan gap $\lambda_{\mathrm{nt}} = 2.000 < \sqrt{5} < 2\sqrt{2}$.

---

## 4. $\mathbb{F}_2$ Elliptic Weil Splitting, Tropical Invariants, and Eisenstein–Nauru Recovery

**Theorem 4.1:** $Y = \mathrm{GP}(12, 5)$ is bipartite, $3$-regular, girth $6$ (zero $4$-cycles; Lean 4 Theorems 5–8), with pure integer spectrum $\{+3^1, +2^6, +1^3, 0^4, -1^3, -2^6, -3^1\}$ and exact $\mathbb{F}_2$ elliptic Weil factorization:

$$\zeta_Y(u)^{-1} = (1-u^2)^{13}(1-4u^2)(1+2u^2)^4(1-u+2u^2)^3(1+u+2u^2)^3(1-2u+2u^2)^6(1+2u+2u^2)^6,$$

realizing **all five** elliptic curve isogeny classes over $\mathbb{F}_2$ (Lean 4 Theorem 10):

| $a_2$ | Mult. | Ihara factor | Smooth Weierstrass model over $\mathbb{F}_2$ | $\#E(\mathbb{F}_2)$ | Type |
| ---: | :---: | :--- | :--- | :---: | :--- |
| $+2$ | $6$ | $1 - 2u + 2u^2$ | $y^2 + y = x^3 + x + 1$ | $1$ | Supersingular |
| $+1$ | $3$ | $1 - u + 2u^2$ | $y^2 + xy = x^3 + x^2 + 1$ | $2$ | Ordinary |
| $0$ | $4$ | $1 + 2u^2$ | $y^2 + y = x^3$ | $3$ | Supersingular |
| $-1$ | $3$ | $1 + u + 2u^2$ | $y^2 + xy = x^3 + 1$ | $4$ | Ordinary |
| $-2$ | $6$ | $1 + 2u + 2u^2$ | $y^2 + y = x^3 + x$ | $5$ | Supersingular |

Exact directed prime cadence counts $\pi_Y(m)$ ($6 \le m \le 24$, even): `24, 108, 216, 564, 2232, 8820, 28560, 104292, 380664, 1401744` (verified via Ihara–Bass in Python Gate D3, direct $72\times 72$ Hashimoto traces in Rust `test_d3`, and $m = 18$ Ramanujan corridor in Lean 4 Theorem 38; `NEG-M24`). The three free bipartition-swapping involutions $g_c: u_r \leftrightarrow v_{5r+c}$ ($c \in \{2, 6, 10\}$) make $Y$ the bipartite double of the $12$-vertex **Truncated Tetrahedron** $G_{12} = \mathrm{Cay}(A_4, \{s, r, r^{-1}\})$ (spectrum $\{+3^1, +2^3, 0^2, -1^3, -2^3\}$).

> **Remark 4.2 (Scope of integral Weil splitting and Bruhat–Tits uniformization):** Quadratic splitting into $\mathbb{F}_2$ elliptic Weil factors follows directly from integrality of $\operatorname{Spec}(A_Y) \subset \{0, \pm 1, \pm 2, \pm 3\}$; it eliminates Paper #01's irreducible genus-$4/5$ octic obstruction rather than constituting arithmetic evidence by itself. Likewise, *every* finite $(q+1)$-regular graph of genus $g \ge 2$ admits a Schottky uniformization $T_{q+1}/\Gamma$ on the Bruhat–Tits tree of $\mathrm{PGL}_2(\mathbb{Q}_q)$; genuine arithmeticity (commensurability with a definite quaternion order) is established constructively for $Y$ in Sections 5–6 and for the $3$-adic companion $Z$ in Section 7 via Hurwitz $B_2$.

**Theorem 4.3 (Tropical Invariants):**
- **Raynaud component group:** $K(Y) \cong \mathbb{Z}/5 \oplus \mathbb{Z}/5 \oplus \mathbb{Z}/5 \oplus \mathbb{Z}/30 \oplus \mathbb{Z}/120 \oplus \mathbb{Z}/360$, of pure $5$-smooth order $|K(Y)| = 162{,}000{,}000 = 2^7\cdot 3^4\cdot 5^6$ (exact $23\times 23$ SNF certified in Python Gate D4 and directly via explicit unimodular matrices $U_Y, V_Y \in \mathrm{GL}_{23}(\mathbb{Z})$ in Lean 4 Theorem 34; arithmetic order factorization in Theorem 11).
- **Divisorial gonality:** Exhaustive Dhar burning across all $20{,}474$ effective divisors of degrees $2 \le d \le 5$ with $D(u_0) \ge 1$ proves $\operatorname{gon}(Y) = 6$, attained by a single reduced prime hexagon $D_{\mathrm{hex}} = \mathrm{C} + \mathrm{C}\sharp + \mathrm{D} + \mathrm{f}\sharp\mathrm{m} + \mathrm{a}\flat\mathrm{m} + \mathrm{c}\sharp\mathrm{m}$ ($r = 1$). None of the $39$ involutions has a tree quotient ($\beta_1 \in \{4^6, 5^9, 6^{18}, 7^6\}$), so $C_Y$ is not hyperelliptic.

**Theorem 4.4 (Eisenstein–Nauru $\{6,3\}_{(2,2)}$ recovery, Dirac-cone mechanism, and $+30.90\%$ gap transfer):**
- **Exact $36/36$ isomorphism & falsifier `F31`:** On the Eisenstein ring $\mathbb{Z}[\omega]$ ($\omega^2 + \omega + 1 = 0, j = 0$, conductor $1$) modulo the principal ideal $\mathfrak{a} = (2(1-\omega))$ of norm $N = 12$ ($\mathbb{Z}[\omega]/\mathfrak{a} \cong \mathbb{F}_4 \times \mathbb{F}_3$), the closed-form bijection $\varphi(A_{a,0}) = u_{-2a}$, $\varphi(A_{a,1}) = v_{5-2a}$, $\varphi(B_{a,0}) = u_{1-2a}$, $\varphi(B_{a,1}) = v_{-2a}$ maps all $36/36$ honeycomb edges of $\{6,3\}_{(2,2)}$ onto $\mathrm{GP}(12,5)$ (Lean 4 Theorem 23; Python Gate D10; Rust `test_d10`). By contrast, the unit-shifted ideal $(2(1+\omega))$ has norm $4 \ne 12$ (falsifier `F31`).
- **Dirac-cone & Van Hove Bloch mechanism:** The $12$ dual reciprocal momenta of $\Lambda_{(2,2)} = \langle(2,2), (-2,4)\rangle$ under Wallace's dispersion $\pm|1 + e^{ik_1} + e^{ik_2}|$ hit the graphene Dirac points $K, K'$ ($\lambda = 0^4$), Van Hove saddle points $M_1, M_2, M_3$ ($\lambda = \pm 1^3$), $\Gamma$ ($\lambda = \pm 3^1$), and a $D_6$ ring ($\lambda = \pm 2^6$).
- **Even-parity $\langle T, PLR\rangle$ decomposition & $+30.90\%$ gap gain:** $s = \langle -,6,6\rangle = T_6 \circ P$, $g = \langle +,1,5\rangle = T_3 \circ (LR)^2$, $g^{-1} = \langle +,11,7\rangle = T_9 \circ (RL)^2$, with $(g^2 s)^2 = \mathrm{id}$ (Lean 4 Theorem 24), and the spectral gap jumps by $\Delta_Y / \Delta_X = 1 / (3 - \sqrt{5}) = (3 + \sqrt{5})/4 \approx 1.309017$ ($+30.90\%$).

---

## 5. $2$-Adic Lamé Moduli Space, Rational Arithmetic Classification, and $\mathrm{SU}(2)$ Wilson Holonomy

**Proposition 5.1 (`NEG-M17`):** $|\operatorname{Aut}(Y)| = 144 = 12(g - 1)$ lifts via the Herrlich–Cornelissen–Kato Lamé amalgam $\tilde{\Gamma} = S_3 *_{\mathbb{Z}_2} V_4$ ($\chi = -\frac{1}{12}$, Lean 4 Theorem 12), whose index-$144$ kernel $\Gamma_Y$ is torsion-free of rank $13$. Split involutions $\det(b) \in -(\mathbb{Q}_2^\times)^2$ cannot lift $\tilde{\Gamma}$ into $\mathrm{PGL}_2(\mathbb{Q}_2)$ because $v_2(q^2 - p^2) \ge 3 \neq 1$ for all odd $p, q \in \mathbb{Z}_2$ (Lean 4 Theorem 14); non-split involutions $b_p = \begin{psmallmatrix}p & 1 \\ p+1 & -p\end{psmallmatrix}$ ($p \equiv 1 \pmod 4$) yield two disjoint $1$-parameter $\mathbb{Q}_2$-families.

**Theorem 5.2 (Universal Fricke–Vogt Law):** Every discrete embedding $\tilde{\Gamma} \hookrightarrow \mathrm{PGL}_2(L)$ acting properly on $T_3$ is determined up to conjugacy by $x = \tau(ta)$ ($v_2(x) = -1$), generates the ambient quaternion algebra

$$B(x) = \left(\frac{-3,\; x(x-3)}{\mathbb{Q}(x)}\right),$$

and satisfies exact universal trace polynomials $\tau(ta) = x$, $\tau(ta\cdot ta^2) = (x-1)^2$, $\tau((ta)^2 ta^2) = x(x-2)^2$, $\tau((ta)^3 ta^2) = (x^2-3x+1)^2$, and $\tau(\gamma_6) = (x^3 - 6x^2 + 9x - 2)^2$.

**Theorem 5.3 (Complete Rational Arithmetic Classification):** A rational modulus $x \in \mathbb{Q}$ produces an arithmetic Nauru curve $C_Y(x)/\mathbb{Q}_2$ over $\mathbb{Q}$ **if and only if** $x \in \{\frac{1}{2}, \frac{3}{2}, \frac{5}{2}\}$ (Lean 4 Theorem 15):

1. **$x = \frac{3}{2}$ in $B_3 = (-3,-1)_{\mathbb{Q}}$ ($D = 6$):** Maximal order $\mathcal{O}_3 = \mathbb{Z}[1,\omega,j,\omega j]$, $t = (2\omega+1)(1+j)$ ($\operatorname{nrd} = 6$), Hensel-lifted $\mathbb{Q}_2$-embedding via $q = \frac{1+\sqrt{-7}}{2} \equiv 38 \pmod{64}$, shortest cadence $\gamma_6 = (ta)^6/27 = 4 - 3\omega + 3j - 3\omega j$ ($\operatorname{trd} = 11$, $\operatorname{nrd} = 64$, $\tau(\gamma_6) = \frac{121}{64} < 4$; Lean 4 Theorems 16–19).
2. **$x = \frac{5}{2}$ in $B_5 = (-3,-5)_{\mathbb{Q}}$ ($D = 10$):** Maximal order $\mathcal{O}_5 = \mathbb{Z}[1,\omega,t,\omega t]$, $b = j$, $t = \frac{5i+k}{3}$ ($\operatorname{nrd} = 10$), $\tau(\gamma_6) = \frac{121}{64}$, $\tau(w_8) = \frac{169}{256}$.
3. **$x = \frac{1}{2}$ in $B_5 = (-3,-5)_{\mathbb{Q}}$ ($D = 10$):** Maximal order $\mathcal{O}_5 = \mathbb{Z}[1,\omega,t,\omega t]$, $b = j$, $t = \frac{i+k}{3}$ ($\operatorname{nrd} = 2$), $\gamma_6 = 7 + 5t + 5\omega t$ ($\operatorname{trd} = 9$, $\operatorname{nrd} = 64$, $\tau(\gamma_6) = \frac{81}{64} < 4$).
4. **Non-arithmetic rational witness ($x = \frac{9}{2}$):** $u = 0$ gives $t_0 = \begin{psmallmatrix}0 & 1 \\ -2 & 0\end{psmallmatrix}$, realizing $Y$ and $|\operatorname{Aut}| = 144$ with $\tau(\gamma_6) = \frac{4225}{64} \approx 66.02 > 4$.

**Corollary 5.4 (Intrinsic Compact $\mathrm{SU}(2)$ Wilson-Loop Holonomy):** Every definite quaternion algebra $B/\mathbb{Q}$ ($B \otimes \mathbb{R} \cong \mathbb{H}$) projects nonzero words $w$ onto compact holonomies $U(w) = w / \sqrt{\operatorname{nrd}(w)} \in \mathrm{SU}(2)$ satisfying $\tau(w) = 4\cos^2\theta \le 4$ (Lean 4 Theorem 25) and lattice Wilson action $S_W(w) = 1 - \frac12\sqrt{\tau(w)} \in [0, 1]$, taking exact rational values **$S_W \in \{\frac{5}{16}, \frac{7}{16}, \frac{19}{32}, \frac{4}{9}\}$** across all four definite arithmetic uniformizations — strictly separated from all four non-arithmetic hyperbolic walls ($\Gamma_5$: $\frac{49}{4} = 12.25$; canonical $\mathrm{Dic}_6$: $\frac{1156}{81} \approx 14.27$; Tonnetz $X$: $\frac{7225}{256} \approx 28.22$; Nauru $x = \frac92$: $\frac{4225}{64} \approx 66.02$).

---

## 6. All-Primes Congruence vs. Non-Congruence Towers and Borel-Level Exclusion

- **Theorem 6.1 (Complete All-Primes Congruence Classification, `NEG-M23`, `NEG-M24`):** Fixing the canonical edge-inverting surjection $\rho_6 : \tilde{\Gamma} \twoheadrightarrow \operatorname{Aut}(Y)$ ($\operatorname{ord}(t_0 a_Y) = 6$; the second surjection $\rho_{12}: t \mapsto b_Y t_0$ with $\operatorname{ord}(b_Y t_0 a_Y) = 12$ is canonically exchanged by the universal algebraic twin duality $\tau((bt)a) = 3 - x$, giving $(B(x), \rho_6) \cong (B(3-x), \rho_{12})$; Lean 4 Theorem 38):
  - **At $x = \frac{3}{2}$ in $B_3$ ($D = 6$, self-twin for both $\rho_6, \rho_{12}$): strictly non-congruence $V_4$-cover of $K_{3,3}$.** $\Gamma_Y(\frac{3}{2}) \trianglelefteq_{V_4} \Gamma(3) \trianglelefteq_{18} \mathcal{O}_3[\frac{1}{2}]^1/\{\pm 1\} \trianglelefteq_2 \tilde{\Gamma}$, where $T_3/\Gamma(3) = K_{3,3}$ (genus-$4$ congruence Shimura curve $X^6(\Gamma(3))$). By Strong Approximation on $\mathrm{SL}_1(B_3)$ (confirmed by mod-$5$ joint surjection onto $\operatorname{Aut}(Y) \times A_5$ of order $8{,}640$), **$\Gamma_Y(\frac{3}{2})$ is arithmetic yet strictly non-congruence**.
  - **At $(B_5, x = \frac{5}{2}, \rho_6) \cong (B_5, x = \frac{1}{2}, \rho_{12})$ ($D = 10$): genuine congruence Shimura curve $\Gamma(3\mathfrak{P}_5)$ (`NEG-M23`).** With the ramified prime ideal $\mathfrak{P}_5 = b\mathcal{O}_5$ above $5\mid 10$ ($|\mathfrak{P}_5/5\mathcal{O}_5| = 25$, $(\mathcal{O}_5/\mathfrak{P}_5)^1/\{\pm 1\} \cong C_3$ of order $3$, quotient $\Theta_3$ genus $2$) and split prime $3\nmid 10$ ($(\mathcal{O}_5/3\mathcal{O}_5)^1/\{\pm 1\} \cong A_4$ of order $12$, quotient $Q_3$ genus $5$, folded to $K_4$ under $t$), all `33/33` Schreier generators of $\Gamma_Y(\frac52)$ are trivial mod $3\mathcal{O}_5$ (`|H_3|=1, |H_9|=27`) AND mod $\mathfrak{P}_5$ (`|H_5|=25, |H_25|=3,125`), forcing exact equality at index $36 = 12\cdot 3$:
    $$\Gamma_Y\bigl(\tfrac52\bigr) = \Gamma(3)\cap\Gamma(\mathfrak{P}_5) = \Gamma(3\mathfrak{P}_5) \trianglelefteq_{A_4\times C_3} \mathcal{O}_5[\tfrac12]^1/\{\pm 1\} \trianglelefteq_4 \tilde{\Gamma}.$$
    Thus $C_Y(\frac52, \rho_6) \cong C_Y(\frac12, \rho_{12})$ IS a **genuine congruence Shimura curve** (missed by Borel $X_0^{10}(N)$ because $\Gamma(3)$ is principal and $\mathfrak{P}_5 \mid 10$).
  - **At $(B_5, x = \frac{1}{2}, \rho_6) \cong (B_5, x = \frac{5}{2}, \rho_{12})$ ($D = 10$): strictly non-congruence $V_4$-cover of $X^{10}(\Gamma(3\mathfrak{P}_5))/V_4 \leftrightarrow K_{3,3}$.** All `33/33` Schreier generators are trivial mod $\mathfrak{P}_5$ (`|H_5|=25, |H_25|=3,125`), generate $V_4 \trianglelefteq A_4$ mod $3\mathcal{O}_5$ (`|H_3|=4, |H_9|=108`), and surject onto $\mathrm{PSL}_2(\mathbb{F}_7)$ (`|H_7|=168`), giving congruence closure $\Gamma_{\mathrm{cong}}(\frac12) = \Gamma_3^{V_4}\cap\Gamma(\mathfrak{P}_5)$ of index $9$ ($T_3/\Gamma_{\mathrm{cong}} = K_{3,3}$, genus $4$, matching $X^{10}(\Gamma(3\mathfrak{P}_5))/V_4$ rather than $X^6(\Gamma(3))$) and a **strictly non-congruence normal $V_4$-cover** of index $4$ by Strong Approximation (Python Gate D7, Rust Gate 5, Lean 4 Theorem 36).
- **Theorem 6.2 (`NEG-M18` — Zero Borel-level realizations):** Zero-PARI Manin modular symbols $T_2$ across all $18$ distinct levels $M = DN/2 \in \{105, \dots, 345\}$ confirm `0/19` genus-$13$ Borel-level Shimura curves $X_0^D(N)$ over $\mathbb{Q}$ and `0/22` degree-$\le 4$ Brandt graphs match $Y$.

---

## 7. Complete $3$-Adic Arithmetic Resolution of $\mathrm{Dic}_6$ via Hurwitz $B_2$, RCT Control, and Dual-Prime $D = 6$ Synthesis

- **Proposition 7.1 (`NEG-M21` — $3$-Adic $\mathrm{Dic}_6$ Census, Exact Tropical Invariants, & Canonical Obstruction):** $\mathrm{Dic}_6$ admits exactly $18$ connected $4$-regular bipartite Cayley graphs of genus $25$: **$12$ strictly Ramanujan twins** isomorphic to $Z = \mathrm{Cay}(\mathrm{Dic}_6, \{x, x^{-1}, y, y^3\})$ ($\operatorname{tr}(A_Z^2) = 96$, $\operatorname{tr}(A_Z^4) = 912$, $|\operatorname{Aut}(Z)| = 96 = 4(g-1)$, $\mathrm{Stab}_0(Z) \cong V_4$, $Z/\langle x^4\rangle \cong K_{4,4}$, $\lambda_{\mathrm{nt}} = 3 < 2\sqrt{3}$, exact kernel-checked SNF $K(Z) \cong \mathbb{Z}/4\mathbb{Z} \oplus (\mathbb{Z}/52\mathbb{Z})^2 \oplus \mathbb{Z}/1820\mathbb{Z} \oplus \mathbb{Z}/21840\mathbb{Z}$ of order $|K(Z)| = 429{,}923{,}020{,}800 = 2^{12}\cdot 3\cdot 5^2\cdot 7^2\cdot 13^4$ in Lean 4 Theorem 35, exact `43`-involution quotient census $\beta_1(Z/\langle\sigma\rangle) \in \{7^2, 11^{24}, 13^{17}\}$ proving non-hyperellipticity and non-biellipticity, and exact divisorial gonality $\operatorname{gon}(Z) = 8$ proved via exhaustive `157,166`-divisor Dhar burning in Python Gate D9 / Rust Gate 8 + constructive reduced witness $D_{\mathrm{Dic}_6} = \langle y\rangle + x\langle y\rangle = \{0,1,6,7,12,13,18,19\}$ / $6$-ring $C_6$ pullback in Lean 4 Theorem 37) and **$6$ boundary twins** $C_{12}[2K_1]$ ($\operatorname{tr}(A^4) = 1{,}152, \lambda_{\mathrm{nt}} = 2\sqrt{3}$). Lifting $(x,y)$ naively onto $T_4$ via $\gamma_X = \begin{psmallmatrix}3 & 0 \\ 0 & 1\end{psmallmatrix}, \gamma_Y = \begin{psmallmatrix}2 & 1 \\ 1 & 2\end{psmallmatrix}$ yields $w_4 = \gamma_Y \gamma_X \operatorname{adj}(\gamma_Y) \gamma_X$ with $\operatorname{tr} = 34, \det = 81, \tau = \frac{1156}{81} \approx 14.27 > 4$ (`NEG-M21`; Lean 4 Theorem 27).
- **Theorem 7.2 (Explicit $3$-Adic Arithmetic Resolution of $\mathrm{Dic}_6$ in Hurwitz $B_2$, $D = 6, p = 3$):** Swapping the ramified and split primes of $D = 2\cdot 3 = 6$ from Nauru's $B_3$ to the Hurwitz algebra $B_2 = (-1,-1)_{\mathbb{Q}}$ ($\mathcal{O}_2 = \mathbb{Z}[1, i, j, \frac{1+i+j+k}{2}]$, $a = i+j, b = i-j$ of norm $2$, $t_x = i+j+k, t_y = i-j+k$ of norm $3$) constructs an explicit arithmetic genus-$25$ Mumford curve $C_Z/\mathbb{Q}_3$:
  - **Corrected length-$4$ relator & falsifier `F33`:** $w_4 = (t_y b)(t_x a)(b t_y)(t_x a)/4 = 5 + 6i - 2j + 4k \in \mathcal{O}_2$ ($\operatorname{trd} = 10, \operatorname{nrd} = 81, \tau = \frac{100}{81} < 4, S_W = \frac{4}{9}$), whereas placing $t_y b$ in the third factor gives $-1 - 8j + 4k$ ($\operatorname{trd} = -2$) and perturbed $t'_x = 1 + i + j$ breaks $\operatorname{trd} = 0$ and anticommutation (Lean 4 Theorem 28).
  - **Hensel $3$-adic embedding & universal all-lengths $T_4$ freeness:** $s = \sqrt{-2} \equiv 356{,}989 \pmod{3^{12}}$ (Lean 4 Theorem 29) embeds $\mathcal{O}_2 \hookrightarrow M_2(\mathbb{Z}_3)$ with $12/12$ distinct mod-$3$ nonzero image-line transitions, proving by structural induction that **every** nonempty reduced word of arbitrary length $\ell \ge 1$ is strictly nonzero mod $3$ (Lean 4 Theorem 30).
  - **Exact $32$ surjections, Hurwitz normalizer tower, constructive $K_{4,4}$ normality, and non-congruence index $3$ (`NEG-M22`):** Both $\mathcal{O}_2[\frac13]^1/\{\pm 1\}$ ($\chi = -\frac16$, normal index $4$ with quotient $V_4$) and $\tilde{\Gamma}_3$ ($\chi = -\frac14$, index $6$) lie inside $N = \mathrm{Norm}_{B_2^\times}(\mathcal{O}_2[\frac13])/\mathbb{Q}^\times$ ($\chi = -\frac{1}{24}$, $[N:\Gamma_Z] = 576 = 4\cdot 144 = 6\cdot 96$; Lean 4 Theorem 33). All $32$ surjections $\tilde{\Gamma}_3 \twoheadrightarrow \operatorname{Aut}(Z)$ yield even-$(v_2,v_3)$ Schreier generators (index $144$ in $\mathcal{O}_2[\frac13]^1/\{\pm 1\}$), splitting $16/16$ into principal $\Gamma(4)$ vs. level-$8\mathcal{O}_2$ inside $(\mathcal{O}_2/8\mathcal{O}_2)^1/\{\pm 1\}$ (order $384$, $|H_8| = 8$, exact congruence index $48$), with double-coset quotient **$K_{4,4} \cong Z/\langle x^4\rangle$ across all $32/32$ surjections**. Constructively, the order-$3$ central deck automorphism $L_{x^4} \in \operatorname{Aut}(Z)$ lifts to $q_{x^4} \in \tilde{\Gamma}_3 \cap \mathcal{O}_2[\frac13]^1/\{\pm 1\}$ landing in $H_8 \bmod 8\mathcal{O}_2$ across all $32/32$ surjections (directly proving $\Gamma_{\mathrm{cong}} = \langle \Gamma_Z, q_{x^4}\rangle$ and $\Gamma_Z \trianglelefteq_{C_3} \Gamma_{\mathrm{cong}}$); moreover $|H_{16}| = 64$ (permanent stabilization at index $3{,}072/64 = 48$) and $|H_5| = 60 = |A_5|$ (full mod-$5$ surjection) across all $32/32$. Combined with Strong Approximation ($|\mathrm{PSL}_2(\mathbb{F}_p)| > 6 = |S_3|$ for all $p \ge 5$, Lean 4 Theorems 31–32), $\Gamma_Z \trianglelefteq_{C_3} \Gamma_{\mathrm{cong}}$ is a strict **non-congruence cyclic $C_3$-cover** of index $144/48 = 3$ (Python Gate D11, Rust `test_d11`).
- **Theorem 7.3 (`NEG-M20` — Exhaustive $19$-Pair Genus-$25$ $3$-Adic Borel Shimura Exclusion):** All $19$ genus-$25$ pairs $(D, N)$ with $3 \mid D$ and $\gcd(D, N) = 1$ ($9$ torsion-free, $10$ with elliptic torsion; $\max \phi(D)\psi(N) = 320$) yield **`0/19` survivors** under zero-PARI Manin $T_3$ over $\mathbb{F}_{1000003}$ (LMFDB-calibrated at $M \in \{11, 14, 23, 37\}$; sole $\pm\sqrt{3}$-survivor $(1122, 1)$ at $M = 374, e_3 = 8$ attains $\operatorname{null}(T_3^2 - 3I) = 4$ yet $\operatorname{null}(T_3^2 - 9I) = 0$; Python Gate D12, Rust `test_d12`).

**Keyed SplitMix64 RCT Control (`seed = 0x2ad1caa0125`, $N = 200$):** Random $24$-vertex $3$-regular bipartite graphs yield mean $\lambda_{\mathrm{nt}} = 2.5673$, min $\lambda_{\mathrm{nt}} = 2.3248$, $197/200$ Ramanujan, $1/200$ girth $\ge 6$, and **$0/200$** matching or beating Nauru's $\lambda_{\mathrm{nt}} = 2.000$ (bit-exact replay verified).

| Invariant | Tonnetz $X$ (Paper #01) | Nauru $Y = \mathrm{GP}(12, 5)$ | $\mathrm{Dic}_6$ Twin $Z$ |
| :--- | :--- | :--- | :--- |
| Bruhat–Tits tree | $T_3$ of $\mathrm{PGL}_2(\mathbb{Q}_2)$ | $T_3$ of $\mathrm{PGL}_2(\mathbb{Q}_2)$ | $T_4$ of $\mathrm{PGL}_2(\mathbb{Q}_3)$ |
| Lattice / $\|V\|, \|E\|, g$ | $\{6,3\}_{(4,2)}$; $24, 36, 13$ | $\{6,3\}_{(2,2)}$; $24, 36, 13$ | $4$-reg.; $24, 48, 25$ |
| $\lambda_{\mathrm{nt}}$ vs. Ramanujan | $\sqrt{5} \approx 2.236 < 2\sqrt{2}$ | **$2.000 < 2\sqrt{2}$ ($+30.9\%$)** | **$3.000 < 2\sqrt{3}$** |
| $\mathbb{F}_p$ Weil splitting | Octic ($g \ge 5$ req.) | **All $5/5$ $\mathbb{F}_2$-elliptic** | $\mathbb{F}_3$-ell. + $4\times g{=}2$ |
| Raynaud $\|K\|$ | $2^{15}\cdot 3^2\cdot 23^2$ | **$2^7\cdot 3^4\cdot 5^6$ ($5$-smooth)** | $2^{12}\cdot 3\cdot 5^2\cdot 7^2\cdot 13^4$ |
| Divisorial gonality | $6$ (non-reduced) | **$6$ (single prime hex)** | **$8$ (2-coset)** |
| $\|\operatorname{Aut}(C)\|$ | $24$ | **$144 = 12(g - 1)$** | **$96 = 4(g - 1)$** |
| Arithmetic over $\mathbb{Q}$? | No ($\tau = \frac{7225}{256} > 4$) | **Yes: $B_3$ ($D=6$), $B_5$ ($D=10$)** | **Yes: Hurwitz $B_2$ ($D=6, p=3$)** |
| Compact $\mathrm{SU}(2)$ $S_W$ | Non-unitary ($\tau > 4$) | **$5/16,\; 7/16,\; 19/32$** | **$4/9$ ($\tau = 100/81$)** |
| Congruence tower | — | Cong. ($\frac52$, $\Gamma(3\mathfrak{P}_5)$); non-cong. $V_4$ ($\frac12, \frac32$) | Non-cong. $C_3$ over $K_{4,4}$ |
| Borel $X_0^D(N)$ audit | $0/19$ ($2$-adic) | $0/19$ (`NEG-M18`) | $0/19$ (`NEG-M20`) |
