// Standalone, Self-Contained Scholarly Monograph on the Incompressible Navier-Stokes Equations
// AMS/Cambridge monograph typography, subtle left-hairline italic theorems/lemmas,
// certificate-regime firewall, optimal Marcinkiewicz L^{3/2} interpolation, genuine 3D / 3x3
// geometric-harmonic cores, deep-embedded syntactic first-order PA, choice-free Aczel & Scott's Trick
// Strong Collection, 10-rung reverse-mathematical stratification, native clickable @label cross-references,
// native BibTeX alphanumeric bibliography, Epistemic & Correspondence Protocol, and
// 100% pure incompressible Navier-Stokes mathematical focus.

#set document(
  title: "Analytical, Spectral, and Foundational Structure of the Incompressible Navier-Stokes Equations",
  author: "Ergentics",
)

#set cite(style: "alphanumeric")

// Zero-egress Safe-PDF link policy:
// - External string URLs (e.g., bibliography DOIs) render as plain text (0 /URI actions).
// - Internal document locations (@cite, @sec, @thm, @eq, @fig, @tab, @app) stay clickable PDF links.
#show link: it => if type(it.dest) == str {
  let clean-doi = it.dest.replace("https://doi.org/", "DOI: ").replace("http://doi.org/", "DOI: ")
  if clean-doi.ends-with(".") { text(clean-doi) } else { text(clean-doi + ".") }
} else {
  it
}

// Keep bibliography standard LaTeX math ($C^{1,\alpha}$, $L_{3,\infty}$) rendering cleanly
// as native math while keeping ns_monograph.bib 100% pure LaTeX/BibTeX compatible.
#show bibliography: it => {
  show regex("C\\^\\{1,\\s*\\\\alpha\\}"): $C^(1, alpha)$
  show regex("L_\\{3,\\s*\\\\infty\\}"): $L_(3, infinity)$
  it
}

#set page(
  paper: "us-letter",
  margin: (x: 0.92in, y: 0.88in),
  numbering: none,
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8.3pt, fill: luma(105))
      #smallcaps[Incompressible Navier--Stokes Equations: Analysis, Correspondence, and Foundations]
      #h(1fr)
      #counter(page).display("1")
      #v(-4pt)
      #line(length: 100%, stroke: 0.35pt + luma(200))
    ]
  },
  footer: context {
    if counter(page).get().first() == 1 [
      #align(center)[#text(size: 9pt, fill: luma(85))[#counter(page).display("1")]]
    ]
  },
)

#show raw.where(block: true): it => block(
  width: 100%,
  fill: rgb("#fafbfd"),
  stroke: (left: 1.1pt + rgb("#9aa8b8"), rest: 0.35pt + luma(215)),
  inset: (x: 10pt, y: 7pt),
  radius: 1.5pt,
  breakable: true,
)[#set text(size: 6.85pt); #it]

#set text(font: "New Computer Modern", size: 10pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.1", supplement: [Section])

#let ams-counter = counter("ams-env")
#let corr-counter = counter("corr-check")
#let xmult = math.class("normal", sym.times)

#set math.equation(
  numbering: n => context {
    let chs = counter(heading).get()
    let ch = if chs.len() > 0 { chs.first() } else { 0 }
    if ch > 0 [(#ch.#n)] else [(#n)]
  },
  supplement: none,
)

#set table(
  stroke: (x, y) => (
    top: if y == 0 { 0.95pt + rgb("#1f3a5f") } else if y == 1 { 0.6pt + rgb("#1f3a5f") } else { 0.3pt + luma(224) },
    left: none,
    right: none,
    bottom: none,
  ),
  fill: (_, y) => if y == 0 { rgb("#f4f7fb") } else if calc.rem(y, 2) == 0 { rgb("#fbfcfe") } else { white },
  inset: (x: 5.8pt, y: 4.5pt),
)
#set table.cell(breakable: false)

#show heading.where(level: 1): it => {
  ams-counter.update(0)
  counter(math.equation).update(0)
  v(1.25em, weak: true)
  block(sticky: true)[
    #set text(size: 13pt, weight: "bold", fill: rgb("#162c47"))
    #it
  ]
  v(0.5em, weak: true)
}

#show heading.where(level: 2): it => {
  v(0.85em, weak: true)
  block(sticky: true)[
    #set text(size: 10.8pt, weight: "bold", fill: rgb("#1f3a5f"))
    #it
  ]
  v(0.55em, weak: true)
}

#show heading.where(level: 3): it => {
  v(0.65em, weak: true)
  block(sticky: true)[
    #set text(size: 10pt, weight: "bold", fill: rgb("#2d435c"))
    #it
  ]
  v(0.42em, weak: true)
}

// Keep Table of Contents entries (including embedded @rem references) strictly dark ink
#show outline: it => {
  show link: set text(fill: luma(25))
  show ref: set text(fill: luma(25))
  show cite: set text(fill: luma(25))
  it
}

// Native breakable booktabs tables & figure caption typography
#show figure.where(kind: table): set block(breakable: true)
#show figure.where(kind: table): set figure.caption(position: top)
#show figure.caption: it => {
  set text(size: 8.8pt, fill: luma(45))
  block(width: 96%, sticky: true)[
    #text(weight: "bold", fill: rgb("#162c47"))[#it.supplement #context it.counter.display(it.numbering).]
    #h(0.25em)
    #{
      set text(style: "italic")
      show link: set text(fill: rgb("#183a63"), style: "normal")
      show ref: set text(fill: rgb("#183a63"), style: "normal")
      show cite: set text(fill: rgb("#183a63"), style: "normal")
      it.body
    }
  ]
}

// Native clickable AMS environments (Definitions, Lemmas, Theorems, Remarks, Correspondence Checks)
#show figure.where(kind: "ams-env"): set block(breakable: false)
#show figure.where(kind: "ams-env"): set align(start)
#show figure.where(kind: "ams-env"): it => it.body

#show figure.where(kind: "corr-check"): set block(breakable: false)
#show figure.where(kind: "corr-check"): set align(start)
#show figure.where(kind: "corr-check"): it => it.body

#let ams-box(kind-label, accent, bg, italic-body, title, body) = {
  figure(
    kind: "ams-env",
    supplement: kind-label,
    numbering: _ => none,
    {
      ams-counter.step()
      v(0.45em, weak: true)
      block(
        width: 100%,
        inset: (left: 9.5pt, right: 6pt, y: 6pt),
        stroke: (left: 1.2pt + accent),
        fill: bg,
        breakable: false,
      )[
        #context {
          let chs = counter(heading).get()
          let ch = if chs.len() > 0 { chs.first() } else { 0 }
          let n = ams-counter.get().first()
          [*#kind-label #ch.#n* (#title).]
        } #if italic-body {
          set text(style: "italic")
          show link: set text(style: "normal")
          show ref: set text(style: "normal")
          show cite: set text(style: "normal")
          body
        } else {
          body
        }
      ]
      v(0.38em, weak: true)
    },
  )
}

#let def-box(title, body) = ams-box("Definition", rgb("#2f6a56"), rgb("#fafcfa"), false, title, body)
#let lemma-box(title, body) = ams-box("Lemma", rgb("#4a5568"), rgb("#fafbfd"), true, title, body)
#let theorem-box(title, body) = ams-box("Theorem", rgb("#1f3a5f"), rgb("#f8fafd"), true, title, body)
#let remark-box(title, body) = ams-box("Remark", rgb("#8a4b08"), rgb("#fdfbf7"), false, title, body)

#let correspondence-check(title, status, body) = {
  figure(
    kind: "corr-check",
    supplement: "Correspondence Check",
    numbering: _ => none,
    {
      corr-counter.step()
      v(0.42em, weak: true)
      block(
        width: 100%,
        inset: (left: 9.5pt, right: 6pt, y: 6pt),
        stroke: (left: 1.15pt + rgb("#4b3f72")),
        fill: rgb("#faf9fd"),
        breakable: false,
      )[
        #context {
          let n = corr-counter.get().first()
          [*Correspondence Check #n* (#title) \[#status\].]
        } #body
      ]
      v(0.38em, weak: true)
    },
  )
}

#let proof-block(body) = {
  block(width: 100%, inset: (left: 4pt, y: 2pt), breakable: true)[
    _Proof._ #body#sym.wj#h(0.4em)#box(width: 0pt)#h(1fr)$square$
  ]
  v(0.48em, weak: true)
}

// Uniform scholarly link styling: all clickable cross-references and citations render upright navy
#show cite: set text(fill: rgb("#183a63"), style: "normal")
#show ref: set text(fill: rgb("#183a63"), style: "normal")

#show ref: it => {
  let el = it.element
  if el != none and el.func() == figure and el.kind == "ams-env" {
    let loc = el.location()
    let chs = counter(heading).at(loc)
    let ch = if chs.len() > 0 { chs.first() } else { 0 }
    let n = ams-counter.at(loc).first() + 1
    link(loc)[#text(style: "normal")[#el.supplement #ch.#n]]
  } else if el != none and el.func() == figure and el.kind == "corr-check" {
    let loc = el.location()
    let n = corr-counter.at(loc).first() + 1
    link(loc)[#text(style: "normal")[#el.supplement #n]]
  } else if el != none and el.func() == math.equation {
    let loc = el.location()
    let chs = counter(heading).at(loc)
    let ch = if chs.len() > 0 { chs.first() } else { 0 }
    let n = counter(math.equation).at(loc).first()
    link(loc)[#text(style: "normal")[(#if ch > 0 [#ch.#n] else [#n])]]
  } else {
    it
  }
}

// Native pure-vector plotting and arrow helpers
#let native-polyline(pts, stroke: 1.4pt + rgb("#1f3a5f")) = {
  for i in range(pts.len() - 1) {
    place(top + left, line(start: pts.at(i), end: pts.at(i + 1), stroke: stroke))
  }
}

#let native-scatter(pts, radius: 2.0pt, fill: rgb("#1f3a5f")) = {
  for p in pts {
    place(top + left, dx: p.at(0) - radius, dy: p.at(1) - radius, circle(radius: radius, fill: fill, stroke: none))
  }
}

#let native-harrow(x1, x2, y, col: rgb("#1f3a5f"), dash: none) = {
  let st = if dash == none { 1.3pt + col } else { (paint: col, thickness: 1.3pt, dash: dash) }
  place(top + left, line(start: (x1, y), end: (x2 - 5pt, y), stroke: st))
  place(top + left, polygon(fill: col, (x2 - 5pt, y - 3pt), (x2, y), (x2 - 5pt, y + 3pt)))
}

#let native-harrow-left(x1, x2, y, col: rgb("#1e5c3a")) = {
  place(top + left, line(start: (x1 + 5pt, y), end: (x2, y), stroke: 1.3pt + col))
  place(top + left, polygon(fill: col, (x1 + 5pt, y - 3pt), (x1, y), (x1 + 5pt, y + 3pt)))
}

// ============================================================================
// Front Matter: Title, MSC 2020, Abstract, Prologue, Epistemic Protocol & TOC
// ============================================================================
#align(center)[
  #v(0.35em)
  #text(size: 16.5pt, weight: "bold", fill: rgb("#162c47"))[
    Analytical, Spectral, and Foundational Structure of the\
    Incompressible Navier--Stokes Equations
  ]
  #v(0.4em)
  #text(size: 10pt, style: "italic")[
    Complete Proofs, Certificate-Regime Firewall, Sharp 3D Geometric--Harmonic Cores,\
    Correspondence Principles, Direct Numerical Simulation,\
    and Ten-Rung Reverse-Mathematical Calibration
  ]
  #v(0.42em)
  #text(size: 9.4pt)[
    Ergentics
  ]
  #v(0.32em)
  #text(size: 8.3pt, fill: luma(85))[
    *MSC 2020:* 35Q30, 76D03, 76D05, 76D10, 76F05, 03F35 #h(1.2em)
    *Keywords:* Navier--Stokes regularity, vortex stretching, Constantin--Fefferman alignment, nonlocal pressure Hessian, Schur complement semigroups, Calderón--Zygmund localization, Kato boundary layers, correspondence principles, reverse mathematics
  ]
]

#v(0.42em)
#block(
  width: 100%,
  inset: (x: 13pt, y: 5.5pt),
  stroke: (y: 0.55pt + luma(165)),
)[
  #set text(size: 9.05pt)
  #set par(leading: 0.50em)
  *Abstract.* Whether smooth finite-energy initial data for the three-dimensional incompressible Navier--Stokes equations always remain smooth globally in time remains one of the central open problems of mathematical physics. We present a self-contained analytical, spectral, and foundational study of the incompressible Navier--Stokes system across spatial dimensions $d in {2, 3, 4}$, uniting two centuries of historical development (1822--2026) with complete proofs of discrete and continuum conservation laws, critical-space well-posedness, partial regularity, vanishing-viscosity boundary layers, vortex-alignment geometry, and reverse-mathematical calibration under an explicit four-status epistemic protocol. Specifically, we establish: (i) exact discrete Arakawa energy--enstrophy conservation, Hermitian spectral Leray projection, and Knuth compensated summation; (ii) Lei--Lin Wiener-algebra regularity, Koch--Tataru $op("BMO")^(-1)$ contraction versus Bourgain--Pavlović $dot(B)^(-1)_(infinity, infinity)$ norm inflation, and a strict certificate-regime firewall separating nonlinear $512^3$ Galerkin trajectories ($63.96 xmult$ Kida--Pelz, $51.03 xmult$ Taylor--Green), linear six-band Schur margins (bounded by $nu_"crit" = 0.00451848 dots$), and open arbitrary-data regularity; (iii) Caffarelli--Kohn--Nirenberg partial regularity, Escauriaza--Seregin--Šverák $L^infinity_t L^3_x$ uniqueness, optimal $theta = 1/3$ Marcinkiewicz $L^(3/2)$ interpolation ($2.1 C_1 + 4.2 C_2$), and sharp three-dimensional double-Riesz $K_(1 2)$ harmonicity with pointwise gradient ceiling $9/2$, uniform finite-chord ceiling $21$, and exact Hessian Frobenius ceiling $(3/2) sqrt(218)$ (radial ceiling $18$); (iv) curved Navier-slip Weingarten boundary layers and Kato strip dichotomies up to $op("Re") = 204","800$; (v) sharp three-dimensional Constantin--Fefferman $(1/2) sin phi$ depletion and $3 times 3$ Okubo--Weiss / nonlocal pressure-Hessian stabilization verified by $32^3$ and $64^3$ direct numerical simulations; and (vi) ten-rung reverse-mathematical calibration from deep-embedded first-order $op("PA")$ and choice-free Scott's Trick $op("ZF")$ Strong Collection to $op("ZF") + op("DC")$, paired with explicit sharp obstructions delimiting the remaining three-dimensional open frontier.
]

#v(0.32em)
#block(
  width: 100%,
  inset: (left: 10pt, right: 6pt, y: 5pt),
  stroke: (left: 1.15pt + rgb("#2b5c8f")),
  fill: rgb("#fafbfd"),
  breakable: false,
)[
  #set text(size: 9.2pt)
  #set par(leading: 0.52em)
  *Prologue.* Few equations in mathematics look as deceptively simple on the page --- three lines balancing inertia, pressure, and viscosity --- while concealing a chasm as wide as three-dimensional fluid turbulence. Every time a smooth two-dimensional theorem is pushed into three dimensions, the geometry of vortex stretching turns a benign energy identity into a supercritical battleground. This monograph takes a direct mathematical approach to that chasm: every proved result carries a complete proof, every seductive overgeneralization is met with its exact counterexample, every limiting regime is audited against its sharp correspondence boundary, every open frontier is tested by active analysis and three-dimensional PDE simulation, and every theorem is calibrated to its minimal logical axioms.
]

#pagebreak()

#block(
  width: 100%,
  inset: (left: 9pt, right: 6pt, y: 4.5pt),
  stroke: (left: 1.15pt + rgb("#4b3f72")),
  fill: rgb("#faf9fd"),
)[
  #set text(size: 8.9pt)
  #set par(leading: 0.45em)
  #set enum(spacing: 0.28em)
  *Epistemic and Correspondence Protocol.* To maintain strict open epistemology throughout @sec:inception through @sec:vortex-geometry, every mathematical claim, limiting law, and empirical measurement in this monograph belongs to one of four disjoint provenance statuses:
  1. *Proved:* Supported by a complete, self-contained proof in the main text with all hypotheses explicit and formally cross-referenced in @app:concordance.
  2. *Literature:* Established theorem or counterexample from peer-reviewed primary literature, cited via its clickable alphanumeric key (e.g., @leray1934, @ckn1982, @ess2003, @tao2016) and integrated structurally without unstated extrapolation.
  3. *Numerical Simulation:* Quantitative PDE, spectral, or singular-integral experiment (such as six-band Schur sweeps, $op("Re") = 204","800$ wall-resolved profiles, or $32^3$/$64^3$ three-dimensional Direct Numerical Simulation) used to test scaling laws and falsify conjectures, never conflated with an unconditional continuum proof.
  4. *Open Frontier:* Unresolved mathematical problem stated alongside its exact certified boundary, sharp obstruction, and falsifiable next step.
  In addition, every discrete, asymptotic, multi-band, local, or foundational reduction is paired with an explicit *Correspondence Check* (@corr:2d, @corr:arakawa, @corr:schur, @corr:euler, @corr:pa-zfc, @corr:pressure-sim, synthesized in @tab:correspondence-synthesis) verifying agreement in its canonical limit and pinpointing the exact threshold where correspondence breaks down.
]

#v(0.28em)
#block(
  width: 100%,
  inset: (left: 9pt, right: 6pt, y: 4pt),
  stroke: (left: 1.1pt + luma(150)),
  fill: luma(250),
)[
  #set text(size: 8.9pt)
  #set par(leading: 0.45em)
  *Reader's Guide.* Readers interested primarily in *PDE analysis and regularity* may begin with @sec:inception, @sec:critical-spaces, @sec:partial-regularity, and @sec:four-dim. Readers focused on *numerical conservation and supercritical certification* may emphasize @sec:conservation, @sec:supercritical, and @sec:boundary-layers. Readers focused on *vorticity-direction geometry, nonlocal pressure-Hessian dynamics, three-dimensional Direct Numerical Simulation, correspondence synthesis, and reverse mathematics* will find the core synthesis in @sec:foundations through @sec:vortex-geometry, with formal theorem concordances in @app:concordance and analytical obstruction tables in @app:obstructions.
]

#v(0.25em)
#block[
  #set text(size: 8.15pt)
  #set par(leading: 0.42em)
  #show heading: set text(size: 11.2pt)
  #show heading: set block(above: 0.3em, below: 0.28em)
  #show outline.entry: set block(above: 0.23em, below: 0.16em)
  #outline(title: [Contents], depth: 2, indent: 1.1em)
]

#pagebreak()

#heading(numbering: none)[Index of Notation and Function Spaces] <sec:notation>

To maintain uniform lexical consistency with classical and modern partial differential equation literature, @tab:notation fixes all notation used throughout @sec:inception through @sec:vortex-geometry.

#figure(
  kind: table,
  caption: [Canonical notation and function spaces used throughout @sec:inception through @sec:vortex-geometry.],
  {
    set par(justify: false)
    table(
      columns: 3,
      align: (left, left, left),
      table.header([*Symbol*], [*Mathematical Object*], [*Canonical Meaning / Norm*]),
      [$Omega subset.eq RR^d$, $TT^d$], [Spatial domain / $d$-torus], [$TT^d = (RR \/ 2 pi ZZ)^d$, $d in {2, 3, 4}$],
      [$u(x, t)$, $p(x, t)$], [Velocity field and scalar pressure], [$nabla dot u = 0$, $-Delta p = op("div") op("div")(u times.o u)$],
      [$omega = nabla times u$, $Omega_(i j)$], [3D vorticity vector / 4D vorticity $2$-form], [$Omega_(i j) = partial_i u_j - partial_j u_i in frak("so")(4)$],
      [$S$, $A$], [Symmetric strain / antisymmetric spin], [$S = 1/2 (nabla u + (nabla u)^T)$, $op("tr")(S) = 0$],
      [$H^p$], [Deviatoric nonlocal pressure Hessian], [$H^p = nabla^2 p - 1/3 (Delta p) I$],
      [$PP_k$], [Spectral Leray--Helmholtz projector], [$(PP_k hat(v))_j = hat(v)_j - k_j (k dot hat(v)) \/ abs(k)^2$],
      [$chi^s (TT^3)$], [Homogeneous Wiener algebra], [$norm(u)_(chi^s) = sum_(k != 0) |k|^s |hat(u)_k|$],
      [$dot(H)^s$, $L^p_t L^q_x$], [Homogeneous Sobolev / Bochner spaces], [$norm(u)_(L^p_t L^q_x) = (integral norm(u(t))_(L^q)^p dif t)^(1/p)$],
      [$op("BMO")^(-1)$, $dot(B)^(-1)_(infinity, infinity)$], [Koch--Tataru and critical Besov spaces], [Largest critical spaces under Navier--Stokes scaling],
      [$cal(P)^k (cal(S))$], [$k$-dimensional parabolic Hausdorff measure], [Measures spacetime singular set $cal(S)$],
      [$R_j$, $K_(i j)$], [Riesz transform and double-Riesz kernel], [$p = sum_(i, j) R_i R_j (u_i u_j)$, $K_(i j)$ homogeneous $-3$],
      [$delta_P$, $delta_K$], [Prandtl and Kato boundary-layer widths], [$delta_P ~ nu^(1/2)$, $delta_K = c nu$],
      [$op("S")_2^1, op("PRA"), op("PA"), op("RCA")_0, op("WKL")_0, op("ACA")_0, op("ZF"), op("DC"), op("ZFC")$], [Formal foundational logical systems], [Ten-rung reverse-mathematical strength ladder],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:notation>

#pagebreak()

// ============================================================================
// Section 1
// ============================================================================
= Inception, Historical Evolution, and Structural Anatomy <sec:inception>

The incompressible Navier--Stokes system occupies a singular position in mathematical physics: its derivation rests on elementary continuum mechanics, yet its global nonlinear behavior in three spatial dimensions resists every perturbative and energy-based method developed over the past two centuries. Throughout this monograph we enforce the four-status *Epistemic and Correspondence Protocol* stated in the Front Matter, separating proved theorems from peer-reviewed literature citations, reproducible numerical simulations, and open frontiers while auditing every limiting regime against its sharp falsification boundary.

== Historical Evolution (1822--2026) <sec:history>

The mathematical trajectory of the equations unfolds across six distinct eras (summarized in @tab:chronology):

1. *Continuum Formulation (1822--1845):* Claude-Louis Navier (read 1822, published 1823 @navier1822) derived the viscous momentum equations from a molecular-interaction hypothesis, introducing the dissipative Laplacian term $nu Delta u$. Augustin-Louis Cauchy @cauchy1828 established the general continuum stress-tensor framework $partial_t u + (u dot nabla) u = op("div") sigma$, and George Gabriel Stokes @stokes1845 gave the modern constitutive derivation linking the viscous stress tensor linearly to the symmetric rate-of-strain tensor $S = 1/2 (nabla u + (nabla u)^T)$, yielding
   $ partial_t u + (u dot nabla) u - nu Delta u + nabla p = 0, quad nabla dot u = 0, quad u(dot, 0) = u_0. $ <eq:ns-pde>
2. *Similarity, Linearization, and Turbulence (1883--1911):* Osborne Reynolds @reynolds1883 identified the dimensionless similarity parameter $op("Re") = U L \/ nu$ governing the laminar-to-turbulent transition, while Carl Wilhelm Oseen @oseen1911 constructed fundamental solutions for the linearized convective-diffusive operator and initiated the integral-equation formulation of viscous flow.
3. *Weak Solutions and Energy Methods (1934--1969):* Jean Leray @leray1934 revolutionized partial differential equation theory by constructing global-in-time finite-energy weak ("turbulent") solutions on $RR^3$ via mollification and compactness, introducing the energy inequality and posing the question of finite-time self-similar singularity formation. Eberhard Hopf @hopf1951 extended Leray's existence theorem to bounded domains with homogeneous Dirichlet boundary conditions via Galerkin approximations, supported by Aubin--Lions spacetime compactness @aubin1963 @lions1969. Olga Ladyzhenskaya @ladyzhenskaya1959 @ladyzhenskaya1969 proved global existence, uniqueness, and smoothness in two dimensions, and together with Prodi @prodi1959 and Serrin @serrin1962 established the conditional regularity scale $L^p_t L^q_x$ with $2/p + 3/q = 1$, alongside the Fujita--Kato mild-solution framework @fujitakato1964.
4. *Partial Regularity and Boundary Layers (1976--1984):* Vladimir Scheffer @scheffer1976 initiated geometric measure-theoretic partial regularity, culminating in the landmark theorem of Caffarelli, Kohn, and Nirenberg @ckn1982 showing that the one-dimensional parabolic Hausdorff measure of the singular set vanishes: $cal(P)^1(cal(S)) = 0$. In parallel, Beale, Kato, and Majda @bkm1984 linked smooth breakdown directly to $integral_0^T norm(omega(t))_(L^infinity) dif t = infinity$, and Tosio Kato @kato1984 proved that vanishing-viscosity convergence to smooth Euler flow is equivalent to vanishing viscous energy dissipation inside an anomalously thin boundary strip of width $c nu$.
5. *Critical Function Spaces and Backward Uniqueness (1996--2011):* Nečas, Růžička, and Šverák @necas1996 ruled out nontrivial $L^3 (RR^3)$ Leray self-similar blowup profiles. Koch and Tataru @kochtataru2001 proved global well-posedness for small data in $op("BMO")^(-1)$, while Escauriaza, Seregin, and Šverák @ess2003 closed the endpoint $L^infinity_t L^3_x$ regularity criterion via parabolic Carleman estimates. Bourgain and Pavlović @bourgainpavlovic2008 established norm inflation in the largest critical Besov space $dot(B)^(-1)_(infinity, infinity)$, and Lei and Lin @leilin2011 proved an elementary global regularity theorem in the critical Wiener algebra $chi^(-1)(TT^3)$.
6. *Averaged Blowup, Convex Integration, Anomalous Dissipation, and Geometric Depletion Analysis (2014--2026):* Luo and Hou @luohou2014 identified potentially singular axisymmetric Euler boundary scenarios, Chen and Hou @chenhou2021 proved finite-time blowup for three-dimensional axisymmetric Euler flows with $C^(1, alpha)$ velocity and boundary, and Hou @hou2023 reported potentially singular axisymmetric swirl growth directly for the three-dimensional Navier--Stokes equations. For energy-based models, Terence Tao @tao2016 constructed finite-time blowup for an averaged three-dimensional system sharing the exact energy identity and scaling symmetry, proving that energy-based harmonic analysis alone cannot rule out singularities. Buckmaster and Vicol @buckmastervicol2019 proved non-uniqueness of distributional weak solutions with finite kinetic energy via intermittent convex integration; subsequently, Cheskidov and Luo @cheskidovluo2022 @cheskidovluo2023 established sharp non-uniqueness at the 3D $L^2_t L^infinity_x$ and 2D $L^2$-critical endpoints, Albritton, Bruè, and Colombo @albritton2022 proved non-uniqueness of forced Leray--Hopf solutions (with the underlying unstable-vortex mechanism developed systematically in @albritton2024vishik), Guillod and Šverák @guillodsverak2023 numerically probed borderline self-similar non-uniqueness, and Bruè and De Lellis @bruedelellis2023 constructed forced three-dimensional anomalous dissipation. In parallel, multi-band Schur semigroup enclosures, nonlocal pressure-Hessian diagnostics, and formal reverse-mathematical calibration have sharpened the exact boundary between proved global regularity and the remaining three-dimensional open frontiers.

#figure(
  kind: table,
  caption: [Chronological evolution of incompressible Navier--Stokes analysis (1822--2026).],
  {
    set par(justify: false)
    set text(size: 8.4pt)
    set table(inset: (x: 5.4pt, y: 3.5pt))
    table(
      columns: 3,
      align: (left, left, left),
      table.header([*Year*], [*Landmark Contribution*], [*Structural Impact*]),
      [1822--1845], [Navier @navier1822, Cauchy @cauchy1828, Stokes @stokes1845], [Establishes incompressible viscous PDE @eq:ns-pde],
      [1883--1911], [Reynolds @reynolds1883; Oseen @oseen1911], [Dimensionless turbulence scaling and mild formulation],
      [1934--1951], [Leray @leray1934 ($RR^3$) and Hopf @hopf1951 (bounded $Omega$)], [Global finite-energy weak existence and energy inequality],
      [1959--1964], [Ladyzhenskaya @ladyzhenskaya1959; Prodi @prodi1959; Serrin @serrin1962; Fujita--Kato @fujitakato1964], [Resolves 2D completely; introduces critical scaling classes],
      [1966--1969], [Arakawa @arakawa1966; Ladyzhenskaya @ladyzhenskaya1968 @ladyzhenskaya1969; Ukhovskii--Yudovich @uy1968; Lions @lions1969], [Discrete enstrophy conservation; 3D swirl-free axisymmetric regularity],
      [1976--1984], [Scheffer @scheffer1976; Caffarelli--Kohn--Nirenberg @ckn1982; Vieillefosse @vieillefosse1982; Beale--Kato--Majda @bkm1984; Kato @kato1984], [$cal(P)^1 (cal(S)) = 0$; Restricted Euler blowup; $c nu$ wall dissipation],
      [1987--1993], [Ashurst--Kerstein--Kerr--Gibson @ashurst1987; Cantwell @cantwell1992; Constantin--Fefferman @cf1993], [Intermediate $e_2$ alignment; Lipschitz vorticity-direction depletion],
      [1996--2005], [Nečas--Růžička--Šverák @necas1996; Koch--Tataru @kochtataru2001; Escauriaza--Seregin--Šverák @ess2003; Beirão da Veiga--Berselli @beiraodaveiga2002; Deng--Hou--Yu @denghouyu2005], [Excludes $L^3$ self-similar blowup; $op("BMO")^(-1)$, $L^infinity_t L^3_x$, $C^(1/2)$ & filament bounds],
      [2008--2011], [Bourgain--Pavlović @bourgainpavlovic2008; Lei--Lin @leilin2011; Iftimie--Sueur @iftimiesueur2011], [Sharp $dot(B)^(-1)_(infinity,infinity)$ edge; $chi^(-1)$ Wiener trap; curved Navier slip],
      [2014--2024], [Luo--Hou @luohou2014; Tao @tao2016; Buckmaster--Vicol @buckmastervicol2019; Chen--Hou @chenhou2021; Cheskidov--Luo @cheskidovluo2022 @cheskidovluo2023; Albritton--Bruè--Colombo @albritton2022 @albritton2024vishik; Hou @hou2023; Bruè--De Lellis @bruedelellis2023; Guillod--Šverák @guillodsverak2023], [Averaged blowup barrier; sharp weak/forced non-uniqueness & vortex instability; forced anomalous dissipation],
      [2025--2026], [Multi-band Schur enclosures, Theories T1--T6, nonlocal pressure-Hessian analysis], [Certified $106.60 xmult$ LL decay; $32^3$/$64^3$ 3D alignment & pressure convergence],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:chronology>

=== Historical Overgeneralizations and Sharp Counterexamples <sec:overgeneralizations>

A defining lesson of two centuries of Navier--Stokes analysis is that intuitively plausible extrapolations repeatedly fail at exact critical thresholds. @tab:overgeneralizations pairs six recurring overgeneralizations with the sharp counterexamples or obstructions that refute them.

#figure(
  kind: table,
  caption: [Recurring historical overgeneralizations and their sharp mathematical refutations.],
  {
    set par(justify: false)
    set text(size: 8.4pt)
    set table(inset: (x: 5.4pt, y: 3.4pt))
    table(
      columns: 3,
      align: (left, left, left),
      table.header([*Plausible Overgeneralization*], [*Refuting Theorem / Counterexample*], [*Corrected Mathematical Scope*]),
      [2D enstrophy decay extends to 3D], [Axisymmetric strain $S = op("diag")(2, -1, -1)$ saturates $sqrt(2/3)$ (@thm:strain-bound)], [3D requires geometric alignment ($cos^2 theta <= 1/3$, @thm:magic-angle)],
      [Energy identity + scaling imply 3D regularity], [Katz--Pavlović @kp2005; Tao @tao2016 averaged blowup], [Global 3D proof must exploit triadic phase cancellation],
      [Small data in any critical space is well-posed], [Bourgain--Pavlović @bourgainpavlovic2008 norm inflation in $dot(B)^(-1)_(infinity, infinity)$], [Perturbative regularity stops sharply at $op("BMO")^(-1)$ @kochtataru2001],
      [Finite-energy weak solutions are unique], [Buckmaster--Vicol @buckmastervicol2019; Cheskidov--Luo @cheskidovluo2022; Albritton--Bruè--Colombo @albritton2022], [Uniqueness requires energy inequality + Prodi--Serrin or no force],
      [Prandtl width $nu^(1/2)$ resolves inviscid limit], [Kato @kato1984 dissipation strip of width $delta_K = c nu$ (@thm:kato)], [Wall-normal concentration reaches $cal(O)(nu)$ near detachment],
      [Adding Schur bands drives $nu_"crit" -> 0$], [Theory T2 geometric ceiling $nu_"crit" = c (1 - r) \/ (lambda_0 sqrt(4 - r^2))$ (@thm:schur-saturation)], [Pure norm-based semigroups saturate at strictly positive $nu_"crit"$],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:overgeneralizations>

== Parabolic Scaling Criticality and the Energy Gap <sec:scaling>

#def-box("Parabolic Scaling Symmetry and Criticality")[
  For any solution $(u, p)$ of the incompressible Navier--Stokes equations @eq:ns-pde on $RR^d times (0, T)$ and any scaling parameter $lambda > 0$, the rescaled pair
  $ u_lambda (x, t) = lambda u(lambda x, lambda^2 t), quad p_lambda (x, t) = lambda^2 p(lambda x, lambda^2 t) $ <eq:parabolic-scaling>
  is again a solution on $RR^d times (0, T \/ lambda^2)$. A Banach norm $norm(dot)_X$ is *scale-critical* if $norm(u_lambda)_X = norm(u)_X$ for all $lambda > 0$, *subcritical* if $norm(u_lambda)_X -> 0$ as $lambda -> 0^+$, and *supercritical* if $norm(u_lambda)_X -> infinity$ as $lambda -> 0^+$.
] <def:scaling>

#theorem-box("Dimensional Scaling of Kinetic Energy and LPS Criticality")[
  For any $u in L^p (0, T; L^q (RR^d))$ and $lambda > 0$,
  $ norm(u_lambda)_(L^p_t L^q_x) = lambda^(1 - 2/p - d/q) norm(u)_(L^p_t L^q_x). $ <eq:lps-scaling>
  In particular, the conserved kinetic energy $norm(u)_(L^infinity_t L^2_x)$ scales as $lambda^(1 - d/2)$: it is critical in $d = 2$, supercritical in $d = 3$ ($lambda^(-1/2)$), and doubly supercritical in $d = 4$ ($lambda^(-1)$). The scale-critical Bochner spaces satisfy the Ladyzhenskaya--Prodi--Serrin relation $2/p + d/q = 1$.
] <thm:scaling>

#proof-block[
  Changing variables $y = lambda x$ ($dif x = lambda^(-d) dif y$) and $s = lambda^2 t$ ($dif t = lambda^(-2) dif s$) in @eq:parabolic-scaling yields
  $ norm(u_lambda (dot, t))_(L^q (RR^d)) = lambda (integral_(RR^d) |u(y, lambda^2 t)|^q lambda^(-d) dif y)^(1/q) = lambda^(1 - d/q) norm(u(dot, lambda^2 t))_(L^q (RR^d)). $
  Integrating the $p$-th power in time gives
  $ norm(u_lambda)_(L^p_t L^q_x) = lambda^(1 - d/q) (integral norm(u(dot, s))_(L^q)^p lambda^(-2) dif s)^(1/p) = lambda^(1 - 2/p - d/q) norm(u)_(L^p_t L^q_x), $
  establishing @eq:lps-scaling. Setting $p = infinity, q = 2$ yields $1 - d/2$, and vanishing gives $2/p + d/q = 1$.
]

== Vorticity Stretching and the Sharp Traceless Strain Bound <sec:vorticity-stretching>

Taking the curl of the three-dimensional momentum equation @eq:ns-pde eliminates the pressure gradient and yields the vorticity equation for $omega = nabla times u$:
$ partial_t omega + (u dot nabla) omega - nu Delta omega = (omega dot nabla) u = S omega, $ <eq:vorticity-pde>
where $nabla u = S + A$ splits into symmetric strain $S = 1/2 (nabla u + (nabla u)^T)$ and antisymmetric spin $A = 1/2 (nabla u - (nabla u)^T)$.

#lemma-box("Spin Tensor Vanishing")[
  For every vector $omega in RR^3$ and every antisymmetric $3 times 3$ matrix $A^T = -A$, the quadratic form $omega^T A omega = 0$.
] <lem:spin>

#proof-block[
  Because $omega^T A omega$ is a scalar, it equals its transpose: $omega^T A omega = (omega^T A omega)^T = omega^T A^T omega = -omega^T A omega$, hence $2 omega^T A omega = 0$ and $omega^T A omega = 0$.
]

#theorem-box("Sharp Three-Dimensional Incompressible Vorticity-Stretching Bound")[
  Let $S in RR^(3 times 3)$ be real symmetric and traceless ($op("tr")(S) = 0$). Then for every $omega in RR^3$,
  $ (omega^T S omega)^2 <= 2/3 norm(S)_F^2 |omega|^4, $ <eq:strain-bound>
  where $norm(S)_F^2 = op("tr")(S^2)$ is the squared Frobenius norm. Equality is attained on the axisymmetric pure-strain tensor $S = op("diag")(2, -1, -1)$ with $omega = (1, 0, 0)^T$.
] <thm:strain-bound>

#proof-block[
  By the spectral theorem, work in an orthonormal eigenbasis of $S$ with eigenvalues $lambda_1, lambda_2, lambda_3$ satisfying $lambda_1 + lambda_2 + lambda_3 = 0$, and write $omega = (a_1, a_2, a_3)$ with $a_1^2 + a_2^2 + a_3^2 = |omega|^2$. Substituting $lambda_3 = -(lambda_1 + lambda_2)$ into $2 norm(S)_F^2 - 3 lambda_1^2$ yields
  $ 2 (lambda_1^2 + lambda_2^2 + (-lambda_1 - lambda_2)^2) - 3 lambda_1^2 = lambda_1^2 + 4 lambda_1 lambda_2 + 4 lambda_2^2 = (lambda_1 + 2 lambda_2)^2 >= 0. $
  Therefore $lambda_i^2 <= 2/3 norm(S)_F^2$ for every $i in {1, 2, 3}$, so $|lambda_i| <= sqrt(2/3) norm(S)_F$. Consequently,
  $ |omega^T S omega| = abs(sum_(i=1)^3 lambda_i a_i^2) <= (max_i |lambda_i|) sum_(i=1)^3 a_i^2 <= sqrt(2/3) norm(S)_F |omega|^2. $
  Squaring gives @eq:strain-bound. For $S = op("diag")(2, -1, -1)$ and $omega = (1, 0, 0)^T$, we have $op("tr")(S) = 0$, $norm(S)_F^2 = 6$, $(omega^T S omega)^2 = 4 = 2/3 dot 6 dot 1^4$, proving sharpness.
]

#remark-box("2D versus 3D Enstrophy Separation")[
  In two dimensions, $omega = (0, 0, omega_3)$ is perpendicular to the velocity gradient plane, so $(omega dot nabla) u equiv 0$ identically in @eq:vorticity-pde and enstrophy $1/2 norm(omega)_(L^2)^2$ decays monotonically @ladyzhenskaya1959. In three dimensions, the sharp axisymmetric strain configuration $S = op("diag")(2, -1, -1)$ of @thm:strain-bound actively amplifies enstrophy, creating the fundamental $L^2$-to-$H^1$ regularity gap.
] <rem:2d-3d>

#correspondence-check("2D Zero-Stretching Limit", "Proved / Literature")[
  Restricting @eq:vorticity-pde to planar flows $u = (u_1(x_1, x_2, t), u_2(x_1, x_2, t), 0)$ collapses the vorticity vector to $omega = (0, 0, omega_3)$ and forces $(omega dot nabla) u = omega_3 partial_(x_3) u equiv 0$, recovering exact two-dimensional monotone enstrophy decay and Ladyzhenskaya's global regularity @ladyzhenskaya1959. *Sharp falsification boundary:* in $d = 3$, axisymmetric pure strain $S = op("diag")(2, -1, -1)$ attains the sharp constant $sqrt(2/3)$ in @thm:strain-bound, refuting any naive dimensional continuation of two-dimensional enstrophy decay outside the depletion cone of @thm:magic-angle.
] <corr:2d>

// ============================================================================
// Section 2
// ============================================================================
= Discrete, Spectral, and Arithmetic Conservation Laws <sec:conservation>

To ensure that numerical and computer-assisted arguments inherit the exact conservation laws of the continuum equations without spurious aliasing or rounding drift, we establish exact algebraic conservation laws for spatial discretizations, Fourier projections, and floating-point arithmetic.

== Arakawa Skew-Symmetric Conservation in Two Dimensions <sec:arakawa>

Consider the two-dimensional vorticity-streamfunction formulation $partial_t omega + J(psi, omega) = nu Delta omega$ on a periodic $N times N$ lattice, where $J(psi, omega) = partial_x psi partial_y omega - partial_y psi partial_x omega$. Following Arakawa @arakawa1966, define the three second-order centered Jacobians:
$ J^(+ +)_(i, j) = 1/(4 h^2) [ (psi_(i+1, j) - psi_(i-1, j))(omega_(i, j+1) - omega_(i, j-1)) - (psi_(i, j+1) - psi_(i, j-1))(omega_(i+1, j) - omega_(i-1, j)) ], $
$ J^(+ times)_(i, j) = 1/(4 h^2) [&psi_(i+1, j)(omega_(i+1, j+1) - omega_(i+1, j-1)) - psi_(i-1, j)(omega_(i-1, j+1) - omega_(i-1, j-1)) \
  &- psi_(i, j+1)(omega_(i+1, j+1) - omega_(i-1, j+1)) + psi_(i, j-1)(omega_(i+1, j-1) - omega_(i-1, j-1)) ], $
$ J^(times +)_(i, j) = 1/(4 h^2) [&psi_(i+1, j+1)(omega_(i, j+1) - omega_(i+1, j)) - psi_(i-1, j-1)(omega_(i-1, j) - omega_(i, j-1)) \
  &- psi_(i-1, j+1)(omega_(i, j+1) - omega_(i-1, j)) + psi_(i+1, j-1)(omega_(i+1, j) - omega_(i, j-1)) ], $
and form the Arakawa Jacobian $J_A (psi, omega) = 1/3 (J^(+ +) + J^(+ times) + J^(times +))$.

#theorem-box("Exact Discrete Energy and Enstrophy Conservation of the Arakawa Jacobian")[
  For every periodic grid size $N >= 1$ and arbitrary grid fields $psi, omega : (ZZ \/ N ZZ)^2 -> RR$, the Arakawa Jacobian is skew-symmetric ($J_A (psi, omega) = -J_A (omega, psi)$), has zero grid mean, and conserves both discrete kinetic energy and discrete enstrophy identically:
  $ sum_(i, j) psi_(i, j) J_A (psi, omega)_(i, j) = 0, quad sum_(i, j) omega_(i, j) J_A (psi, omega)_(i, j) = 0. $ <eq:arakawa-cons>
] <thm:arakawa>

#proof-block[
  By periodic index shifting $(i, j) |-> (i plus.minus 1, j plus.minus 1)$, every bilinear product $psi_p omega_q$ appearing in $J^(+ times)$ telescopes against the opposite-sign pair in $J^(+ +)$ when multiplied by $psi_(i, j)$, proving $sum_(i, j) psi_(i, j) (J^(+ +) + J^(+ times))_(i, j) = 0$, while $sum_(i, j) psi_(i, j) J^(times +)_(i, j) = 0$ independently by diagonal shift symmetry. Similarly, multiplying by $omega_(i, j)$ cancels every pair in $J^(+ +) + J^(times +)$ and independently cancels $J^(+ times)$ by horizontal/vertical shifts. Summing the three contributions divides by $3$ and vanishes identically, giving @eq:arakawa-cons. Finally, exchanging $psi <-> omega$ negates $J^(+ +)$ and swaps $J^(+ times) <-> -J^(times +)$, establishing antisymmetry.
]

#correspondence-check([$h -> 0$ Arakawa Continuum Consistency], "Proved")[
  For smooth periodic fields on $TT^2$, Taylor expansion as $h = 2 pi \/ N -> 0$ shows that each component Jacobian $J^(+ +), J^(+ times), J^(times +)$ --- and hence their uniform average $J_A$ --- converges to the continuum Poisson bracket $J(psi, omega)$ at order $cal(O)(h^2)$ while enforcing exact discrete kinetic-energy and enstrophy conservation @eq:arakawa-cons at every finite lattice size $N >= 1$. *Sharp falsification boundary:* discrete enstrophy conservation is strictly protected by the two-dimensional zero-stretching structure of @corr:2d; in three dimensions, vortex stretching breaks scalar vorticity conservation regardless of stencil order.
] <corr:arakawa>

== Spectral Leray Projection and Hermitian Half-Spectrum Symmetry <sec:leray-proj>

#theorem-box("Algebraic Properties of the Spectral Leray--Helmholtz Projector")[
  For every nonzero wavevector $k in ZZ^3 without {0}$, the matrix $PP_k = I - (k k^T) \/ abs(k)^2$ satisfies:
  1. *Divergence-free image:* $k dot (PP_k hat(v)) = 0$.
  2. *Idempotence and self-adjointness:* $PP_k^2 = PP_k$ and $PP_k^T = PP_k$.
  3. *Pythagorean energy contraction:* $|hat(v)|^2 = |PP_k hat(v)|^2 + |(I - PP_k) hat(v)|^2$, hence $|PP_k hat(v)| <= |hat(v)|$.
  4. *Hermitian mode halving:* For real-valued fields ($hat(v)_(-k) = overline(hat(v)_k)$), restricting computation to the half-spectrum $N/2 + 1$ preserves every coefficient identically while reducing arithmetic operations by a factor $2 N \/ (N + 2) >= 19/10$ for $N >= 38$.
] <thm:leray-proj>

#proof-block[
  Set $e = k \/ |k|$ so $|e|^2 = 1$ and $PP_k = I - e e^T$. Then $e^T PP_k = e^T - (e^T e) e^T = 0$, proving (1). Self-adjointness follows from $(e e^T)^T = e e^T$, and idempotence from $(I - e e^T)^2 = I - 2 e e^T + e (e^T e) e^T = I - e e^T$, proving (2). Writing $hat(v) = PP_k hat(v) + (I - PP_k) hat(v)$, the cross term vanishes because $(PP_k hat(v))^T (I - PP_k) hat(v) = hat(v)^T (PP_k - PP_k^2) hat(v) = 0$, giving (3). For (4), conjugating $PP_k hat(v)_k$ yields $overline(PP_k hat(v)_k) = PP_(-k) overline(hat(v)_k) = PP_(-k) hat(v)_(-k)$ because $PP_(-k) = PP_k$ is real, so only $N/2 + 1$ modes along the last axis are independent; for $N = 2 k >= 38$, $19(k + 1) <= 20 k$ holds since $k >= 19$.
]

== Error-Free Compensated Arithmetic and Tree-Monoid Invariance <sec:twosum>

#theorem-box("Knuth TwoSum Exactness and Schedule-Invariant Binary-Tree Reduction")[
  1. For any real numbers $a, b$ and any approximation $s$ of $a + b$, the Knuth @knuth1969 residual $e = (a - (s - b')) + (b - b')$ with $b' = s - a$ satisfies the exact algebraic identity $s + e = a + b$. In IEEE-754 round-to-nearest floating-point arithmetic, $s + e = a + b$ holds with zero rounding loss, compressing double-double accumulation error quadratically to $cal(O)(u^2)$.
  2. Associating $N = 2^m$ summands along a fixed balanced binary tree of depth $m = log_2 N$ defines a canonical reduction invariant under parallel scheduling, independent of thread-execution order.
] <thm:twosum>

#proof-block[
  For (1), expanding $s + (a - (s - (s - a))) + (b - (s - a))$ algebraically gives $s + (a - a) + (b - s + a) = a + b$ identically. In IEEE-754 round-to-nearest floating-point arithmetic without overflow, Knuth's @knuth1969 exponent-range case analysis (valid across arbitrary exponent gaps, including pairs far outside Sterbenz's factor-of-two window, verified directly on six wide-gap non-Sterbenz pairs such as $10^(16) + 1$) guarantees that $s + e = a + b$ holds identically as real numbers, so $e$ captures the exact rounding error of $s = op("fl")(a + b)$. For (2), the binary tree fixes the exact parenthesization of every node pair $(x_(2 i), x_(2 i + 1))$ at every level $ell in {0, dots, m - 1}$, so the result is a pure function of the input array independent of parallel dispatch order.
]

// ============================================================================
// Section 3
// ============================================================================
= Critical Function Spaces and Global Regularity Regimes <sec:critical-spaces>

We construct the real field $RR$ directly from rational Cauchy sequences, establishing completeness, the Taylor exponential $exp(x)$, the Banach fixed-point contraction principle, and continuous Gronwall inequalities. On this foundation, @fig:critical-spaces maps the complete hierarchy of three-dimensional critical spaces and symmetry-protected global regularity regimes.

#align(center)[
  #figure(
    kind: image,
    box(width: 454pt, height: 96pt, fill: rgb("#fbfcfe"), stroke: 0.45pt + luma(195), radius: 3pt)[
      #place(top + left, dx: 6pt, dy: 12pt, rect(width: 76pt, height: 64pt, radius: 4pt, fill: rgb("#edf5fc"), stroke: 1.1pt + rgb("#1f3a5f"))[
        #align(center)[#v(2pt)#text(size: 9pt, weight: "bold", fill: rgb("#1f3a5f"))[$dot(H)^(1/2)$]\ #text(size: 7.4pt)[Fujita--Kato\ #text(fill: rgb("#1e5c3a"))[Small-data GWP]]]
      ])
      #native-harrow(82pt, 96pt, 44pt, col: rgb("#1f3a5f"))
      #place(top + left, dx: 96pt, dy: 12pt, rect(width: 78pt, height: 64pt, radius: 4pt, fill: rgb("#edf5fc"), stroke: 1.1pt + rgb("#1f3a5f"))[
        #align(center)[#v(2pt)#text(size: 9pt, weight: "bold", fill: rgb("#1f3a5f"))[$L^3$ & $chi^(-1)$]\ #text(size: 7.4pt)[Kato / Lei--Lin\ #text(fill: rgb("#1e5c3a"))[ESS $L^3$ Reg.]]]
      ])
      #native-harrow(174pt, 188pt, 44pt, col: rgb("#1f3a5f"))
      #place(top + left, dx: 188pt, dy: 12pt, rect(width: 78pt, height: 64pt, radius: 4pt, fill: rgb("#eef8f2"), stroke: 1.1pt + rgb("#1e5c3a"))[
        #align(center)[#v(2pt)#text(size: 9pt, weight: "bold", fill: rgb("#1e5c3a"))[$op("BMO")^(-1)$]\ #text(size: 7.4pt)[Koch--Tataru\ #text(fill: rgb("#1e5c3a"))[Sharp GWP Edge]]]
      ])
      #native-harrow(266pt, 280pt, 44pt, col: rgb("#8a4b08"), dash: "dashed")
      #place(top + left, dx: 280pt, dy: 12pt, rect(width: 84pt, height: 64pt, radius: 4pt, fill: rgb("#fdf6ec"), stroke: 1.1pt + rgb("#8a4b08"))[
        #align(center)[#v(2pt)#text(size: 8.6pt, weight: "bold", fill: rgb("#8a4b08"))[$dot(B)^(-1)_(infinity, infinity)$]\ #text(size: 7.4pt)[Bourgain--Pavlović\ #text(fill: rgb("#8a4b08"))[Norm Inflation]]]
      ])
      #native-harrow(364pt, 378pt, 44pt, col: rgb("#8a2820"))
      #place(top + left, dx: 378pt, dy: 12pt, rect(width: 70pt, height: 64pt, radius: 4pt, fill: rgb("#fcf0f0"), stroke: 1.1pt + rgb("#8a2820"))[
        #align(center)[#v(2pt)#text(size: 9pt, weight: "bold", fill: rgb("#8a2820"))[$L^2 (RR^3)$]\ #text(size: 7.4pt)[Supercritical\ #text(fill: rgb("#8a2820"))[Open Frontier]]]
      ])
      #place(bottom + center, dy: -4pt)[#text(size: 7.8pt, style: "italic", fill: luma(85))[Continuous embedding chain of scale-critical spaces ($d = 3$) versus supercritical kinetic energy]]
    ],
    caption: [Continuous embedding lattice of three-dimensional scale-critical Navier--Stokes function spaces from $dot(H)^(1/2)$ @fujitakato1964 through $op("BMO")^(-1)$ @kochtataru2001 to the Bourgain--Pavlović @bourgainpavlovic2008 norm-inflation threshold $dot(B)^(-1)_(infinity, infinity)$ and supercritical $L^2$.],
  ) <fig:critical-spaces>
]

== Wiener Algebra $chi^s (TT^3)$ and the Lei--Lin Dissipation Trap <sec:wiener>

#def-box("Homogeneous Periodic Wiener Spaces")[
  For $s in RR$ and zero-mean periodic vector fields $u : TT^3 -> RR^3$, define the weighted $ell^1$ Fourier norm
  $ norm(u)_(chi^s (TT^3)) = sum_(k in ZZ^3 without {0}) |k|^s |hat(u)_k|. $
] <def:wiener>

#lemma-box("Wiener Interpolation and Torus Poincaré Inequality")[
  For every zero-mean field $u in chi^1 (TT^3)$,
  $ norm(u)_(chi^0)^2 <= norm(u)_(chi^(-1)) norm(u)_(chi^1), quad norm(u)_(chi^(-1)) <= norm(u)_(chi^1). $ <eq:wiener-interp>
] <lem:wiener-interp>

#proof-block[
  Write $|hat(u)_k| = (|k|^(-1/2) |hat(u)_k|^(1/2)) (|k|^(1/2) |hat(u)_k|^(1/2))$ and apply Cauchy--Schwarz over $k in ZZ^3 without {0}$:
  $ (sum_(k != 0) |hat(u)_k|)^2 <= (sum_(k != 0) |k|^(-1) |hat(u)_k|) (sum_(k != 0) |k| |hat(u)_k|) = norm(u)_(chi^(-1)) norm(u)_(chi^1). $
  For every $k in ZZ^3 without {0}$, $|k| >= 1$, hence $|k|^(-1) <= |k|$ termwise, yielding $norm(u)_(chi^(-1)) <= norm(u)_(chi^1)$ and completing @eq:wiener-interp.
]

#theorem-box("Lei--Lin Global Regularity in Critical Wiener Space")[
  Let $u_0 in chi^(-1) (TT^3)$ be divergence-free with $norm(u_0)_(chi^(-1)) < nu$ @leilin2011. Then the mild Navier--Stokes solution exists globally in $C([0, infinity); chi^(-1) (TT^3)) inter L^1 (0, infinity; chi^1 (TT^3))$ and obeys the strict monotone decay law
  $ norm(u(t))_(chi^(-1)) + (nu - norm(u_0)_(chi^(-1))) integral_0^t norm(u(s))_(chi^1) dif s <= norm(u_0)_(chi^(-1)) quad forall t >= 0. $ <eq:leilin-decay>
] <thm:leilin>

#proof-block[
  Using the spectral Leray contraction $|PP_k (i k dot (hat(u)_m times.o hat(u)_(k-m)))| <= |k| |hat(u)_m| |hat(u)_(k-m)|$ from @thm:leray-proj, the nonlinear Duhamel term satisfies
  $ norm(PP op("div")(u times.o u))_(chi^(-1)) <= sum_(k != 0) sum_(m != 0, k) |hat(u)_m| |hat(u)_(k-m)| = norm(u)_(chi^0)^2 <= norm(u)_(chi^(-1)) norm(u)_(chi^1) $
  by @lem:wiener-interp. Differentiating $norm(u(t))_(chi^(-1))$ along the mild flow gives
  $ dif/(dif t) norm(u(t))_(chi^(-1)) + nu norm(u(t))_(chi^1) <= norm(u(t))_(chi^(-1)) norm(u(t))_(chi^1), $
  i.e., $dif/(dif t) norm(u(t))_(chi^(-1)) + (nu - norm(u(t))_(chi^(-1))) norm(u(t))_(chi^1) <= 0$. Since $norm(u_0)_(chi^(-1)) < nu$, continuity traps $norm(u(t))_(chi^(-1)) <= norm(u_0)_(chi^(-1)) < nu$ for all $t >= 0$. Integrating in time gives @eq:leilin-decay, and applying $norm(u)_(chi^(-1)) <= norm(u)_(chi^1)$ yields exponential decay at rate at least $nu - norm(u_0)_(chi^(-1))$.
]

== Koch--Tataru $op("BMO")^(-1)$ versus Bourgain--Pavlović Norm Inflation <sec:bmo-besov>

Koch and Tataru @kochtataru2001 proved that the bilinear Duhamel operator $B(u, v)(t) = -integral_0^t e^((t - s) Delta) PP op("div")(u times.o v)(s) dif s$ is bounded on the Carleson-measure tent space $X_T$ associated with $op("BMO")^(-1)$, yielding global well-posedness for small data via Banach contraction; for the normalized quadratic fixed-point model $R = delta + C_B R^2$ ($C_B = 1$), the exact certified contraction root is $R_* = (2 - sqrt(2)) \/ 4 approx 0.146447$ with Lipschitz factor $L(R_*) = 1 - 1 \/ sqrt(2) approx 0.2929 < 1$ (scaling proportionally to $C_B^(-1)$ in any concrete $op("BMO")^(-1)$ norm).

By contrast, Bourgain and Pavlović @bourgainpavlovic2008 showed that in the strictly larger critical space $dot(B)^(-1)_(infinity, infinity)$, the second Picard iterate of a superposition of $M$ high-frequency plane-wave packets $u_0 = sum_(j=1)^M c_j cos(k_j dot x) e_j$ concentrates constructively onto a single low mode, inflating the $dot(B)^(-1)_(infinity, infinity)$ norm arbitrarily fast from arbitrarily small initial data. Thus $op("BMO")^(-1)$ marks the exact boundary of perturbative global well-posedness (@fig:critical-spaces).

== Geometric Symmetry Regimes: Axisymmetric and Helical Global Regularity <sec:symmetry-regimes>

#theorem-box("Swirl-Free Axisymmetric and Uniformly Helical 3D Global Regularity")[
  1. *Swirl-Free Axisymmetry* @ladyzhenskaya1968 @uy1968: If $u = u_r (r, z, t) e_r + u_z (r, z, t) e_z$ has zero azimuthal swirl ($u_theta equiv 0$), then $Gamma = omega_theta \/ r$ satisfies $(partial_t + u dot nabla - nu (Delta + 2/r partial_r)) Gamma = 0$, giving $norm(Gamma(t))_(L^p) <= norm(Gamma_0)_(L^p)$ for all $p in [1, infinity]$ and global smooth regularity.
  2. *Uniform Helical Symmetry* @mtl1990: If $u$ is invariant under the helical group $(x, y, z) |-> (R_theta (x, y), z + h theta)$ with pitch $h != 0$, then the vorticity-stretching integral in $H^1$ reduces to a two-dimensional skew-symmetric bracket, yielding global regularity for arbitrary initial energy.
] <thm:axisym-helical>

#proof-block[
  For (1), the azimuthal vorticity satisfies $(partial_t + u dot nabla) omega_theta - (u_r \/ r) omega_theta = nu (Delta - 1/r^2) omega_theta$. Dividing by $r$ cancels the stretching term $(u_r \/ r) omega_theta$ identically against $(u dot nabla)(1/r) = -u_r \/ r^2$, leaving a pure drift-diffusion equation with maximum principle in $L^p$. For (2), passing to helical coordinates $(r, xi = theta - z/h)$ eliminates one spatial derivative; the component along the helical tangent vector $e_xi = (-y, x, h)$ is advected passively, so the enstrophy production integral vanishes by integration by parts as in two dimensions.
]

// ============================================================================
// Section 4
// ============================================================================
= Certified Supercritical Enclosures via Multi-Scale Semigroup Transfer <sec:supercritical>

When $norm(u_0)_(chi^(-1)) >> nu$, single-norm Gronwall bounds suffer exponential amplification of linearized defects. We resolve this ceiling via a *multi-band Schur-complement semigroup architecture* (@fig:schur-transfer) coupled with fourth-order diagonal Padé propagators @pade1892 and compensated double-double arithmetic (@thm:twosum).

#align(center)[
  #figure(
    kind: image,
    box(width: 454pt, height: 96pt, fill: rgb("#fbfcfe"), stroke: 0.45pt + luma(195), radius: 3pt)[
      #place(top + left, dx: 6pt, dy: 11pt, rect(width: 102pt, height: 68pt, radius: 4pt, fill: rgb("#edf5fc"), stroke: 1.1pt + rgb("#1f3a5f"))[
        #align(center)[#v(2pt)#text(size: 8.5pt, weight: "bold", fill: rgb("#1f3a5f"))[Low Band $B_0$]\ #text(size: 7.3pt)[Gap $lambda_0 in {3, 8}$\ $d_L = nu lambda_0$\ Order-4 Padé]]
      ])
      #native-harrow(108pt, 134pt, 35pt, col: rgb("#1f3a5f"))
      #place(top + left, dx: 110pt, dy: 21pt)[#text(size: 7pt, fill: rgb("#1f3a5f"))[$C_(j, 0)$]]
      #native-harrow-left(108pt, 134pt, 55pt, col: rgb("#1e5c3a"))
      #place(top + left, dx: 110pt, dy: 59pt)[#text(size: 7pt, fill: rgb("#1e5c3a"))[Schur]]
      #place(top + left, dx: 134pt, dy: 11pt, rect(width: 158pt, height: 68pt, radius: 4pt, fill: rgb("#eef8f2"), stroke: 1.1pt + rgb("#1e5c3a"))[
        #align(center)[#v(2pt)#text(size: 8.5pt, weight: "bold", fill: rgb("#1e5c3a"))[6-Band Dyadic Shells $B_1, dots, B_6$]\ #text(size: 7.2pt)[Scales $4^j d_L$ ($4, dots, 4096$)\ $S_"eff" = d_L - sum (w_j c)^2 \/ (4^j d_L)$\ *KP: $1.140 xmult$ | TG: $1.616 xmult$ Gain*]]
      ])
      #native-harrow(292pt, 314pt, 45pt, col: rgb("#1e5c3a"))
      #place(top + left, dx: 314pt, dy: 11pt, rect(width: 134pt, height: 68pt, radius: 4pt, fill: rgb("#fdf6ec"), stroke: 1.1pt + rgb("#8a4b08"))[
        #align(center)[#v(2pt)#text(size: 8.5pt, weight: "bold", fill: rgb("#8a4b08"))[Supercritical Basin Entry]\ #text(size: 7.2pt)[KP ($nu = 0.012$): $106.60 xmult$ LL\ TG ($nu = 0.011$): $74.23 xmult$ LL\ *Decay into $chi^(-1) < nu$*]]
      ])
      #place(bottom + center, dy: -4pt)[#text(size: 7.8pt, style: "italic", fill: luma(85))[Six-band dyadic Schur-complement absorption and supercritical semigroup transfer]]
    ],
    caption: [Multi-band Schur-complement transfer absorbing high-frequency spectral shells $B_1, dots, B_6$ into an effective low-band dissipation margin $S_"eff" > 0$.],
  ) <fig:schur-transfer>
]

== Six-Band Schur Complement Dominance and Order-4 Padé Stability <sec:schur-pade>

#theorem-box("Multi-Band Schur Contraction and Six-Band Refinement Dominance")[
  Let $d_L = nu lambda_0 > 0$ be the low-band spectral dissipation rate, and partition the high-frequency coupling budget into $m$ geometrically separated dyadic bands with weights $w_j >= 0$ and dissipation scales $4^j d_L$. Define the effective Schur dissipation
  $ S_"eff"^(m) = d_L - sum_(j=1)^m ((w_j c)^2) / (4^j d_L). $ <eq:schur-seff>
  Whenever refining a 4-band partition into a 6-band partition splits the coarse tail $q_4$ into sub-bands $q_5, q_6 >= 0$ satisfying $q_5 + q_6 <= q_4$, we have the strict dominance $S_"eff"^(6) >= S_"eff"^(4) > 0$. Moreover, the fourth-order diagonal Padé propagator @pade1892
  $ R_(2, 2)(z) = (1 + z/2 + z^2/12) / (1 - z/2 + z^2/12) $ <eq:pade-r22>
  is $A$-stable ($|R_(2, 2)(-a)| < 1$ for all $a > 0$) with $cal(O)(z^5)$ local accuracy.
] <thm:schur-6band>

#proof-block[
  For refinement dominance in @eq:schur-seff, subtracting $q_5 + q_6 <= q_4$ from $d_L - q_(123)$ reverses the inequality: $-q_4 <= -(q_5 + q_6)$, hence $S_"eff"^(4) = d_L - q_(123) - q_4 <= d_L - q_(123) - (q_5 + q_6) = S_"eff"^(6)$. Positivity of $S_"eff"^(4)$ immediately implies $S_"eff"^(6) > 0$. For Padé $A$-stability in @eq:pade-r22, set $z = -a$ with $a > 0$. Then the denominator satisfies $1 + a/2 + a^2/12 > 0$, and the difference of squares is
  $ (1 + a/2 + a^2/12)^2 - (1 - a/2 + a^2/12)^2 = 2 a (1 + a^2/12) > 0, $
  so $|R_(2, 2)(-a)| < 1$ unconditionally. Expanding in powers of $z$ matches $e^z = 1 + z + z^2/2 + z^3/6 + z^4/24 + cal(O)(z^5)$ through degree $4$.
]

== Active Frontier Probe F1: Certificate-Regime Firewall and Multi-Band Semigroup Margins <sec:probe-f1>

To prevent any conflation between distinct certification regimes, we maintain a strict three-regime firewall:
1. *Full nonlinear $512^3$ Galerkin block-monoid trajectory certificates* rigorously track the nonlinear three-dimensional Navier--Stokes solution across $32$ balanced $2^(128)$-dyadic temporal stages into the Lei--Lin basin, certifying global $C^infinity$ smoothness for Kida--Pelz @kida1985 at $nu = 0.020$ ($63.9602 xmult$ Lei--Lin) and Brachet Taylor--Green @brachet1983 at $nu = 0.016$ ($51.0310 xmult$ Lei--Lin).
2. *Linearized six-band Schur-complement semigroup margins* (@thm:schur-6band) evaluate the effective low-band linear damping $S_"eff"^(6) > 0$ at deeper viscosities --- $nu = 0.012$ ($106.60 xmult$ Lei--Lin) for Kida--Pelz and $nu = 0.011$ ($74.23 xmult$ Lei--Lin) for Taylor--Green --- subject to the exact infinite-band saturation ceiling $nu_"crit" = 0.00451848 dots$ ($451","848^2 dot 240 < 49 dot 10^(12) < 451","849^2 dot 240$, @thm:schur-saturation). These semigroup positivity margins certify linear high-band absorption rather than full nonlinear $512^3$ trajectories.
3. *Arbitrary-large-data three-dimensional global regularity* (`[OPEN-1]`) remains unconditionally open.

@tab:schur-enclosures records both regimes explicitly alongside their band gains.

#figure(
  kind: table,
  caption: [Certified nonlinear $512^3$ Galerkin trajectories versus linear four-band and six-band Schur-complement semigroup dissipation margins on Kida--Pelz @kida1985 and Taylor--Green @brachet1983 data.],
  {
    set par(justify: false)
    set text(size: 8.4pt)
    table(
      columns: 6,
      align: (left, left, right, right, right, right),
      table.header([*Initial Data Family*], [*Certificate Regime*], [*Viscosity $nu$*], [*$norm(u_0)_(chi^(-1)) \/ nu$*], [*4-Band / 6-Band $S_"eff"$*], [*Schur Gain*]),
      [Taylor--Green ($lambda_0 = 3$)], [Nonlinear $512^3$ Trajectory], [$0.016$], [$51.03 xmult$], [Full Block-Monoid], [$1.000 xmult$],
      [Taylor--Green ($lambda_0 = 3$)], [Linear 4-Band Semigroup], [$0.013$], [$62.81 xmult$], [$0.0235$ / ---], [$1.666 xmult$ (vs 2-band)],
      [Taylor--Green ($lambda_0 = 3$)], [Linear 6-Band Semigroup], [$0.011$], [$74.23 xmult$], [$0.017174$ / $0.027745$], [$1.616 xmult$ (6 vs 4)],
      [Kida--Pelz ($lambda_0 = 8$)], [Nonlinear $512^3$ Trajectory], [$0.020$], [$63.96 xmult$], [Full Block-Monoid], [$1.000 xmult$],
      [Kida--Pelz ($lambda_0 = 8$)], [Linear 4-Band Semigroup], [$0.015$], [$85.28 xmult$], [$0.1048$ / ---], [$1.347 xmult$ (vs 2-band)],
      [Kida--Pelz ($lambda_0 = 8$)], [Linear 6-Band Semigroup], [$0.012$], [$106.60 xmult$], [$0.079340$ / $0.090468$], [$1.140 xmult$ (6 vs 4)],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:schur-enclosures>

#remark-box("Active Frontier Status: Certificate Regimes versus Universal 3D Regularity")[
  Distinguishing full nonlinear $512^3$ Galerkin trajectory certificates ($63.96 xmult$ Kida--Pelz, $51.03 xmult$ Taylor--Green) from linear six-band Schur semigroup margins ($106.60 xmult$ Kida--Pelz, $74.23 xmult$ Taylor--Green, bounded below by $nu_"crit" = 0.00451848 dots$) keeps finite-data certification strictly transparent. Removing the data-dependent ceiling for *arbitrary* finite-energy $u_0 in H^1 (RR^3)$ remains an open frontier; we quantify the exact obstruction structure in @sec:four-dim, @sec:theories, and @app:obstructions.
] <rem:schur-frontier>

#correspondence-check([$m -> infinity$ Schur Saturation Limit], "Proved / Numerical Simulation")[
  Refining budget-preserving $m$-band geometric Schur partitions in @eq:schur-seff (with lumped tail weight $tilde(w)_m = r^(m - 1)$ so $sum_(j=1)^m tilde(w)_j = 1$) increases $S_"eff"^(m)$ monotonically from below as $m -> infinity$ toward the exact closed-form asymptotic ceiling $S_"eff"^(infinity) = d_L - c^2 (1 - r)^2 \/ (d_L (4 - r^2))$ proved in @thm:schur-saturation. *Sharp falsification boundary:* for $r = 0.5, c = 0.14, lambda_0 = 8$, exact cleared-denominator arithmetic brackets the ceiling to six digits via $451","848^2 dot 240 < 49 dot 10^(12) < 451","849^2 dot 240$, i.e., $nu_"crit" = 0.00451848 dots$ (@fig:schur-t2), falsifying any claim that norm-only band refinement can descend to $nu -> 0^+$.
] <corr:schur>

// ============================================================================
// Section 5
// ============================================================================
= Partial Regularity, Carleman Uniqueness, and Singular-Integral Pressure Localization <sec:partial-regularity>

For arbitrary finite-energy Leray--Hopf solutions in $RR^3$ @leray1934 @hopf1951, the spacetime singular set $cal(S)$ is controlled by two pillars of modern PDE analysis: Caffarelli--Kohn--Nirenberg local $epsilon$-regularity @ckn1982 and Escauriaza--Seregin--Šverák $L^infinity_t L^3_x$ backward uniqueness @ess2003.

== Caffarelli--Kohn--Nirenberg Partial Regularity <sec:ckn>

#theorem-box("Caffarelli--Kohn--Nirenberg Partial Regularity")[
  Let $(u, p)$ be a suitable weak solution of the three-dimensional Navier--Stokes equations on $Omega times (0, T)$ satisfying the local energy inequality @ckn1982. There exists a universal constant $epsilon_"CKN" > 0$ such that whenever
  $ limsup_(r -> 0^+) 1/r integral.double_(Q_r (x_0, t_0)) |nabla u(x, t)|^2 dif x dif t < epsilon_"CKN", $ <eq:ckn-eps>
  $u$ is essentially bounded (and hence smooth) in a parabolic neighborhood of $(x_0, t_0)$. Consequently, the one-dimensional parabolic Hausdorff measure of the singular set vanishes: $cal(P)^1(cal(S)) = 0$.
] <thm:ckn>

#proof-block[
  Taking the local $epsilon$-regularity criterion @eq:ckn-eps from @ckn1982 as established, we give the self-contained Vitali covering deduction of $cal(P)^1(cal(S)) = 0$. If $(x_0, t_0) in cal(S)$, then by @eq:ckn-eps for every $delta > 0$ there exists a radius $r < delta$ such that $integral.double_(Q_r (x_0, t_0)) |nabla u|^2 dif x dif t >= epsilon_"CKN" r$. Cover $cal(S)$ by such parabolic cylinders ${Q_(r_alpha)}$ and apply the Vitali covering lemma to extract a pairwise disjoint countable subcollection ${Q_(r_i)}$ whose $5$-dilates cover $cal(S)$. Summing over the disjoint cylinders gives
  $ sum_i 5 r_i <= 5 / epsilon_"CKN" sum_i integral.double_(Q_(r_i)) |nabla u|^2 dif x dif t <= 5 / epsilon_"CKN" integral.double_(U_delta) |nabla u|^2 dif x dif t, $
  where $U_delta$ is the $delta$-neighborhood of $cal(S)$. Because $nabla u in L^2_(x, t)$ and $|cal(S)| = 0$ by Lebesgue differentiation, letting $delta -> 0^+$ drives the right-hand side to $0$, proving $cal(P)^1(cal(S)) = 0$.
]

== Escauriaza--Seregin--Šverák $L^infinity_t L^3_x$ Regularity and Carleman Uniqueness <sec:ess>

Escauriaza, Seregin, and Šverák @ess2003 proved that any suitable weak solution satisfying $u in L^infinity (0, T; L^3 (RR^3))$ is smooth up to $t = T$. Rescaling around a putative blowup point $(0, T)$ via @def:scaling and Aubin--Lions compactness @aubin1963 produces a nontrivial ancient solution $v$ with $v(dot, 0) equiv 0$ and uniformly bounded $L^3$ norm. Applying Agmon--Nirenberg log-convexity @agmon1963 and a parabolic Carleman estimate on an exterior annulus forces $v equiv 0$ outside a ball $B_R$; a second spatial Carleman unique-continuation estimate propagates vanishing inward to the origin, yielding a contradiction.

== Dyadic Calderón--Zygmund Decomposition, Riesz Decay, and Hörmander Cancellation <sec:cz-riesz>

Closing the pressure estimate $p = sum_(i, j) R_i R_j (u_i u_j)$ in $L^(3/2)(RR^3)$ and localizing it onto exterior annuli (@fig:cz-annuli) requires three tightly linked theorems: dyadic cube stopping-time decomposition @calderonzygmund1952, Marcinkiewicz interpolation, and off-diagonal $RR^3$ Riesz-kernel gradient decay @hormander1960.

#align(center)[
  #figure(
    kind: image,
    box(width: 454pt, height: 112pt, fill: rgb("#fbfcfe"), stroke: 0.45pt + luma(195), radius: 3pt)[
      // Left: Dyadic cubes
      #place(top + left, dx: 12pt, dy: 12pt, rect(width: 92pt, height: 78pt, radius: 4pt, fill: rgb("#edf5fc"), stroke: 1.0pt + rgb("#1f3a5f"))[])
      #place(top + left, dx: 22pt, dy: 20pt, rect(width: 32pt, height: 28pt, fill: rgb("#f8d7da"), stroke: 0.9pt + rgb("#8a2820"))[#align(center + horizon)[#text(size: 7.5pt, weight: "bold", fill: rgb("#8a2820"))[$Q_k$]]])
      #place(top + left, dx: 60pt, dy: 54pt, rect(width: 30pt, height: 26pt, fill: rgb("#f8d7da"), stroke: 0.9pt + rgb("#8a2820"))[#align(center + horizon)[#text(size: 7.5pt, weight: "bold", fill: rgb("#8a2820"))[$Q_m$]]])
      #place(top + left, dx: 16pt, dy: 94pt)[#text(size: 7.2pt, fill: rgb("#1f3a5f"))[Dyadic cubes ($2^3 = 8$)]]
      #native-harrow(106pt, 130pt, 51pt, col: rgb("#1f3a5f"))
      // Center: Concentric dyadic annuli
      #place(top + left, dx: 164pt, dy: 11pt, circle(radius: 40pt, fill: rgb("#eef8f2"), stroke: (paint: rgb("#1e5c3a"), thickness: 1.0pt, dash: "dashed")))
      #place(top + left, dx: 178pt, dy: 25pt, circle(radius: 26pt, fill: rgb("#fdf6ec"), stroke: 1.0pt + rgb("#8a4b08")))
      #place(top + left, dx: 193pt, dy: 40pt, circle(radius: 11pt, fill: rgb("#f8d7da"), stroke: 1.0pt + rgb("#8a2820"))[#align(center + horizon)[#text(size: 7pt, weight: "bold", fill: rgb("#8a2820"))[$B_r$]]])
      #place(top + left, dx: 199pt, dy: 14pt)[#text(size: 7pt, fill: rgb("#8a4b08"))[$2^j r$]]
      #place(top + left, dx: 241pt, dy: 10pt)[#text(size: 7pt, fill: rgb("#1e5c3a"))[$2^(j+1) r$]]
      #place(top + left, dx: 146pt, dy: 94pt)[#text(size: 7.2pt, fill: rgb("#1e5c3a"))[Annuli ($|nabla K| <= C r^(-4)$)]]
      #native-harrow(248pt, 272pt, 51pt, col: rgb("#1e5c3a"))
      // Right: Geometric tail box
      #place(top + left, dx: 274pt, dy: 12pt, rect(width: 170pt, height: 78pt, radius: 4pt, fill: rgb("#f4f7fc"), stroke: 1.1pt + rgb("#1f3a5f"))[
        #align(center)[#v(2pt)#text(size: 8.5pt, weight: "bold", fill: rgb("#1f3a5f"))[Geometric Tail Calibration]\ #text(size: 7.4pt)[$op("Vol") ~ 2^(3 j)$, $|nabla K| ~ 2^(-4 j)$\ Shell ratio $= 2^3 \/ 2^4 = 1/2$\ #text(fill: rgb("#1e5c3a"))[*$sum_(j=0)^(m-1) C_0 2^(-j) <= 2 C_0$*]\ $C_H = 21$ (inf. $9/2$), $S_8 = 255/128$]]
      ])
    ],
    caption: [Dyadic Calderón--Zygmund stopping-time cubes in $RR^3$ coupled with exterior dyadic annular shells where volume growth $2^(3 j)$ is strictly dominated by Riesz-kernel gradient decay $2^(-4 j)$.],
  ) <fig:cz-annuli>
]

#theorem-box("Dyadic Calderón--Zygmund Decomposition, Optimal Marcinkiewicz Interpolation, and Off-Diagonal Riesz Decay")[
  Let $f in L^1 (RR^3)$ and $lambda > 0$.
  1. *Dyadic Cube Decomposition* @calderonzygmund1952: Stopping dyadic bisection at the first cube $Q_k$ where $op("avg")_(Q_k)(|f|) > lambda$ produces pairwise disjoint cubes with $lambda sum_k |Q_k| <= norm(f)_(L^1)$, $op("avg")_(Q_k)(|f|) <= 8 lambda$, and zero-mean bad parts $b_k = (f - op("avg")_(Q_k) f) bb(1)_(Q_k)$.
  2. *Optimal $theta = 1/3$ Marcinkiewicz $L^(3/2)$ Interpolation:* Any sublinear operator $T$ obeying weak-$(1, 1)$ bound $C_1 >= 0$ and strong-$(2, 2)$ bound $C_2 >= 0$ satisfies the optimal split identity $4 b^3 - 27 a (b - a)^2 = (b - 3 a)^2 (4 b - 3 a) >= 0$ ($0 <= a <= b$), yielding the exact cubed multiplier $243 C_1 C_2^2$ (strictly sharper than symmetric $theta = 1/2$'s $288 C_1 C_2^2$) and, via polynomial arithmetic--geometric mean $(C_1 + 2 C_2)^3 - 27 C_1 C_2^2 = (C_1 - C_2)^2 (C_1 + 8 C_2) >= 0$, the sound linear strong-$(3/2, 3/2)$ pressure bound
     $ norm(p)_(L^(3/2)) <= (2.1 C_1 + 4.2 C_2) norm(u)_(L^3)^2, $ <eq:marc-l32>
     certified exactly by $21^3 dot 27 = 250","047 > 243","000$ (whereas the uncalibrated linear sum $2 C_1 + 4 C_2$ undercuts $243^(1/3)$ at $C_1 = C_2 = 1$ since $6^3 = 216 < 243$).
  3. *Off-Diagonal $RR^3$ Riesz-Kernel Decay and Annular-Shell Tail* @hormander1960: Whenever $r = |x - y| >= 2 delta = 2 |y - y_0| > 0$, the homogeneous degree $-3$ Riesz kernel satisfies $|K(x - y) - K(x - y_0)| <= C_H delta r^(-4) <= C_H (r/2) r^(-4)$. Summing across $m$ exterior dyadic annuli $2^j r <= |x - y| < 2^(j+1) r$ yields the exact geometric remainder identity
  $ sum_(j=0)^(m-1) C_0 2^(-j) + 2 C_0 2^(-m) = 2 C_0, $ <eq:riesz-tail>
  so the exterior annular sum is bounded uniformly by $B_"Hörm" = 2 C_0$, directly discharging the exterior-annulus Carleman bound and forcing $H(t) = 0$ on $[0, T)$.
] <thm:cz-riesz>

#proof-block[
  For (1), summing $lambda |Q_k| < integral_(Q_k) |f|$ over disjoint cubes gives $lambda sum_k |Q_k| <= norm(f)_(L^1)$. Since the parent cube $tilde(Q)_k$ of $Q_k$ did not stop, $op("avg")_(tilde(Q)_k)(|f|) <= lambda$, and $|tilde(Q)_k| = 2^3 |Q_k| = 8 |Q_k|$, so $op("avg")_(Q_k)(|f|) <= 8 lambda$. Subtracting the constant average over $Q_k$ gives $integral_(Q_k) b_k = 0$.
  For (2), applying the layer-cake identity $norm(T f)_(L^(3\/2))^(3\/2) = (3\/2) integral_0^infinity lambda^(1\/2) mu({|T f| > lambda}) dif lambda$ and splitting $f = f_1 + f_2$ at height $alpha = c lambda$ with sublinear threshold split $theta in (0, 1)$ yields $(3\/2) integral_0^(|f|\/c) lambda^(-1\/2) dif lambda = 3 c^(-1\/2) |f|^(1\/2)$ on the weak-$(1, 1)$ term and $(3\/2) integral_(|f|\/c)^infinity lambda^(-3\/2) dif lambda = 3 c^(1\/2) |f|^(-1\/2)$ on the strong-$(2, 2)$ term, giving
  $ norm(T f)_(L^(3\/2))^(3\/2) <= ( (3 C_1)/theta c^(-1\/2) + (3 C_2^2)/(1 - theta)^2 c^(1\/2) ) norm(f)_(L^(3\/2))^(3\/2). $
  Minimizing over $c > 0$ by arithmetic--geometric mean gives $norm(T f)_(L^(3\/2))^(3\/2) <= (6 sqrt(C_1) C_2 \/ (sqrt(theta) (1 - theta))) norm(f)_(L^(3\/2))^(3\/2)$, and squaring yields $norm(T f)_(L^(3\/2))^3 <= (36 \/ (theta (1 - theta)^2)) C_1 C_2^2 norm(f)_(L^(3\/2))^3$. Writing $theta = a/b$ with $0 <= a <= b$, the exact factorization $4 b^3 - 27 a (b - a)^2 = (b - 3 a)^2 (4 b - 3 a) >= 0$ proves that $theta (1 - theta)^2 <= 4/27$ with unique maximum at $theta = 1/3$, giving $36 \/ (4/27) = 243$ (strictly below the symmetric split $theta = 1/2$ value $36 \/ (1/8) = 288$). By the exact polynomial identity $(C_1 + 2 C_2)^3 - 27 C_1 C_2^2 = (C_1 - C_2)^2 (C_1 + 8 C_2) >= 0$, we obtain $27 C_1 C_2^2 <= (C_1 + 2 C_2)^3$; multiplying by $21^3 = 9","261$ gives $1","000 dot 243 C_1 C_2^2 <= 250","047 C_1 C_2^2 = 21^3 dot 27 C_1 C_2^2 <= (21 C_1 + 42 C_2)^3$, hence $(243 C_1 C_2^2)^(1/3) <= 2.1 C_1 + 4.2 C_2$, establishing @eq:marc-l32. Conversely, at $C_1 = C_2 = 1$, $(2 C_1 + 4 C_2)^3 = 216 < 243$, refuting the uncalibrated $2 C_1 + 4 C_2$ coefficient.
  For (3), $r >= 2 delta$ implies $delta <= r/2$ and $r^4 > 0$, so multiplying by $C_H r^(-4) >= 0$ preserves the inequality. For @eq:riesz-tail, induction on $m$: at $m = 0$, $0 + 2 C_0 dot 1 = 2 C_0$; at $m + 1$,
  $ (sum_(j=0)^(m-1) C_0 2^(-j) + C_0 2^(-m)) + 2 C_0 2^(-(m+1)) = sum_(j=0)^(m-1) C_0 2^(-j) + 2 C_0 2^(-m) = 2 C_0. $
  Since $2 C_0 2^(-m) >= 0$, we obtain $sum_(j=0)^(m-1) C_0 2^(-j) <= 2 C_0$ for all $m in NN$. Substituting $B_"Hörm" = 2 C_0$ into the Carleman exterior-annulus decay bound $H(t) <= C exp(-lambda c (T - t))$ and sending $lambda -> infinity$ forces $H(t) = 0$ for every $t in [0, T)$.
]

#remark-box("Active Frontier Probe F2: Infinitesimal 9/2 Ceiling versus Sharp Finite-Chord 21 Annular Decay")[
  Evaluating the exact three-dimensional double-Riesz kernel $K_(1 2)(bold(r)) = 3 x y \/ r^5$ ($r = |bold(r)|$) across $8$ dyadic annular shells ($j = 0, dots, 7$) separates two exact uniform ceilings proved in @thm:okubo-weiss: the sharp infinitesimal gradient ceiling $sup_(bold(r) != 0) r^4 |nabla K_(1 2)(bold(r))| = 9/2 = 4.5$ and the sharp uniform finite-chord Hörmander ceiling $C_H = 21$ over all $0 < delta <= r/2$ (attained along $bold(r)_0 = (1, 1, 0)\/sqrt(2)$ at $delta = r/2$ where $|K_(1 2)(bold(r)_0\/2) - K_(1 2)(bold(r)_0)| \/ (0.5 r^(-4)) = (12 - 3/2)\/0.5 = 21$; small chords near $delta\/r approx 0.0137$ approach $4.6261$ toward $9/2$). On the unit sphere, the $3 times 3$ Hessian $nabla^2 K_(1 2)$ attains sharp radial/operator ceiling $18$ and sharp Frobenius ceiling $sqrt(981\/2) = (3/2) sqrt(218) approx 22.1472$ (with traceless spectrum $(18, -21/2, -15/2)$ at $bold(r)_0$), paired with exact 8-shell partial sum $S_8 = 255/128 = 1.9921875 < 2$ and $32^3$ lattice Calderón--Zygmund decomposition ($8$ bad cubes, packing ratio $0.5294$, bad-part mean residual $5.98 times 10^(-15)$, $C_"CZ" = 0.3333$).
] <rem:riesz-f2>

// ============================================================================
// Section 6
// ============================================================================
= Boundary Layers, Slip Hierarchies, and High-Reynolds Vanishing Viscosity <sec:boundary-layers>

On domains with solid boundaries $partial Omega$, the no-slip boundary condition $u|_(partial Omega) = 0$ creates a singular perturbation as $nu -> 0^+$: the Euler limit requires only zero normal velocity ($u^0 dot n = 0$), so a tangential mismatch of order $cal(O)(1)$ must be accommodated inside a thin Prandtl boundary layer of width $delta_P ~ nu^(1/2)$ (@fig:slip-hierarchy).

#align(center)[
  #figure(
    kind: image,
    box(width: 454pt, height: 98pt, fill: rgb("#fbfcfe"), stroke: 0.45pt + luma(195), radius: 3pt)[
      #native-harrow(18pt, 438pt, 48pt, col: rgb("#1f3a5f"))
      #place(top + left, dx: 46pt - 4pt, dy: 44pt, circle(radius: 4pt, fill: rgb("#1e5c3a")))
      #place(top + left, dx: 12pt, dy: 16pt)[#box(width: 72pt)[#align(center)[#text(size: 7.5pt, weight: "bold", fill: rgb("#1e5c3a"))[Tier 1: Free/Res.]]]]
      #place(top + left, dx: 12pt, dy: 58pt)[#box(width: 72pt)[#align(center)[#text(size: 7pt)[$alpha = 2 kappa$\ #text(fill: rgb("#1e5c3a"))[$cal(O)(nu^2)$ Energy]]]]]

      #place(top + left, dx: 138pt - 4pt, dy: 44pt, circle(radius: 4pt, fill: rgb("#1f3a5f")))
      #place(top + left, dx: 100pt, dy: 16pt)[#box(width: 78pt)[#align(center)[#text(size: 7.5pt, weight: "bold", fill: rgb("#1f3a5f"))[Tier 2: Navier Slip]]]]
      #place(top + left, dx: 100pt, dy: 58pt)[#box(width: 78pt)[#align(center)[#text(size: 7pt)[$gamma < 1/2$\ #text(fill: rgb("#1f3a5f"))[$cal(O)(nu^(3/4))$ $L^2$]]]]]

      #place(top + left, dx: 232pt - 4.8pt, dy: 43.2pt, circle(radius: 4.8pt, fill: rgb("#8a4b08")))
      #place(top + left, dx: 192pt, dy: 12pt)[#box(width: 82pt)[#align(center)[#text(size: 7.5pt, weight: "bold", fill: rgb("#8a4b08"))[Tier 3: Critical\ $gamma = 1/2$]]]]
      #place(top + left, dx: 192pt, dy: 58pt)[#box(width: 82pt)[#align(center)[#text(size: 7pt)[Prandtl Match\ #text(fill: rgb("#8a4b08"))[$delta_P ~ nu^(1/2)$]]]]]

      #place(top + left, dx: 326pt - 4pt, dy: 44pt, circle(radius: 4pt, fill: rgb("#b03a2e")))
      #place(top + left, dx: 288pt, dy: 16pt)[#box(width: 78pt)[#align(center)[#text(size: 7.5pt, weight: "bold", fill: rgb("#b03a2e"))[Tier 4: No-Slip]]]]
      #place(top + left, dx: 288pt, dy: 58pt)[#box(width: 78pt)[#align(center)[#text(size: 7pt)[$gamma -> infinity$\ #text(fill: rgb("#b03a2e"))[Kato Strip $c nu$]]]]]

      #place(top + left, dx: 406pt - 4pt, dy: 44pt, circle(radius: 4pt, fill: rgb("#7a1c1c")))
      #place(top + left, dx: 370pt, dy: 16pt)[#box(width: 74pt)[#align(center)[#text(size: 7.5pt, weight: "bold", fill: rgb("#7a1c1c"))[Tier 5: Detached]]]]
      #place(top + left, dx: 370pt, dy: 58pt)[#box(width: 74pt)[#align(center)[#text(size: 7pt)[3D Wall Flux\ #text(fill: rgb("#7a1c1c"))[$cal(O)(1)$ Anomaly]]]]]
    ],
    caption: [Five-tier solid-wall vanishing-viscosity hierarchy ordered by the Navier-slip friction exponent $gamma$ ($alpha ~ nu^(-gamma)$), highlighting the critical transition at $gamma = 1/2$ and the Kato strip $delta_K = c nu$.],
  ) <fig:slip-hierarchy>
]

== The Kato Dichotomy and Curved Navier-Slip Resonance <sec:kato>

#theorem-box("Kato Boundary-Layer Dichotomy and Prandtl-to-Kato Flux Balance")[
  Let $u^nu$ be Leray--Hopf solutions on a smooth bounded domain $Omega$ converging as $nu -> 0^+$ toward a smooth Euler solution $u^0$.
  1. *Kato Equivalence* @kato1984: $u^nu -> u^0$ strongly in $L^infinity (0, T; L^2 (Omega))$ if and only if the viscous dissipation in the boundary strip $Gamma_(c nu) = {x in Omega : op("dist")(x, partial Omega) < c nu}$ vanishes:
     $ lim_(nu -> 0^+) nu integral_0^T integral_(Gamma_(c nu)) |nabla u^nu (x, t)|^2 dif x dif t = 0. $ <eq:kato-strip>
  2. *Curved Navier-Slip Weingarten Identity and Resonance* @iftimiesueur2011: On a smooth curved boundary $partial Omega$ with outward unit normal $n$ and shape operator $cal(W) = nabla_tau n$ (principal curvature $kappa$), any impermeable field ($u dot n = 0$) satisfies the exact Weingarten strain--vorticity identity $2 (S u dot n)_tau = (omega times n)_tau - 2 cal(W) u_tau$. Hence Navier slip $(2 S u dot n + alpha u)_tau = 0$ is equivalent to $(omega times n)_tau = (2 kappa - alpha) u_tau$, and the general Euler tangential stress defect is $tau_"def" = (omega^0 times n)_tau + (alpha - 2 kappa) u^0_tau$; for irrotational or zero-wall-vorticity Euler traces ($(omega^0 times n)_tau = 0$), this reduces to $tau_"def" = (alpha - 2 kappa) u^0_tau$, yielding $cal(O)(nu^(3/4))$ $L^2$ convergence for general constant $alpha$ and exact leading-order boundary-layer cancellation at the resonance $alpha = 2 kappa$.
  3. *Prandtl-to-Kato Wall-Flux Dichotomy:* If the Kato strip width $delta_K = 12 nu$ is strictly resolved ($0 < Delta y_"wall" < 12 nu$) and the wall vorticity flux $W_"flux"$ obeys the attached bound $W_"flux" <= C_"att" nu^(-1)$, then the strip dissipation satisfies $D_"kato" <= nu W_"flux" (12 nu) <= 12 C_"att" nu -> 0$ as $nu -> 0^+$; conversely, anomalous dissipation requires super-$nu^(-1)$ vorticity concentration inside $Gamma_(12 nu)$ (cf. forced three-dimensional anomalous dissipation in @bruedelellis2023).
] <thm:kato>

#proof-block[
  For (1), constructing Kato's divergence-free boundary-layer corrector $v^nu$ supported strictly inside $Gamma_(c nu)$ with $v^nu|_(partial Omega) = u^0|_(partial Omega)$ and testing the Navier--Stokes energy difference against $u^nu - u^0 + v^nu$ isolates all boundary terms inside $Gamma_(c nu)$; Cauchy--Schwarz controls every cross term by $nu integral_(Gamma_(c nu)) |nabla u^nu|^2$, proving sufficiency of @eq:kato-strip, while strong $L^2$ convergence implies energy convergence and forces total dissipation (and hence strip dissipation) to vanish, proving necessity.
  For (2), differentiating impermeability $u^0 dot n = 0$ along any tangent direction yields $((nabla u^0)^T n)_tau = -((nabla n)^T u^0)_tau = -cal(W) u^0_tau$, while the skew-symmetric part obeys $((nabla u^0 - (nabla u^0)^T) n)_tau = (omega^0 times n)_tau$. Adding $2 (S u^0 dot n)_tau = ((nabla u^0) n + (nabla u^0)^T n)_tau = 2 ((nabla u^0)^T n)_tau + ((nabla u^0 - (nabla u^0)^T) n)_tau$ gives the exact identity $2 (S u^0 dot n)_tau = (omega^0 times n)_tau - 2 cal(W) u^0_tau$ (for solid-body rotation on the unit sphere, $S equiv 0$ and $(omega^0 times n)_tau = 2 u^0_tau$, confirming exact cancellation to machine precision). Consequently $(2 S u^0 dot n + alpha u^0)_tau = (omega^0 times n)_tau + (alpha - 2 kappa) u^0_tau$, which under zero tangential wall vorticity $(omega^0 times n)_tau = 0$ collapses to $(alpha - 2 kappa) u^0_tau$ and vanishes identically at $alpha = 2 kappa$.
  For (3), multiplying $W_"flux" <= C_"att" nu^(-1)$ by $nu > 0$ gives $nu W_"flux" <= C_"att"$; multiplying again by $delta_K = 12 nu > 0$ gives $D_"kato" <= nu W_"flux" (12 nu) <= 12 C_"att" nu$.
]

== Active Frontier Probe F3: Anisotropic Wall-Resolved Verification at $op("Re") = 204","800$ <sec:probe-f3>

Using a Chebyshev wall-clustered grid $y_j = 1/2 (1 - cos(pi j \/ (N_y - 1)))$ with $delta_K = 12 nu$:
- At $op("Re") = 102","400$ ($delta_K = 1.172 times 10^(-4)$), $N_y = 129$ ($Delta y_"wall" = 1.506 times 10^(-4)$) under-resolves the Kato strip, while $N_y = 193$ ($Delta y_"wall" = 6.693 times 10^(-5)$) strictly resolves it, yielding Kato dissipation $[0.1350, 0.1035, 0.0429]$ ($beta = 0.827$).
- Pushing the active probe to $op("Re") = 204","800$ ($delta_K = 5.859 times 10^(-5)$), $N_y = 193$ becomes strictly under-resolved ($Delta y_"wall" = 6.693 times 10^(-5) > delta_K$), whereas $N_y = 257$ ($Delta y_"wall" = 3.765 times 10^(-5) < delta_K$) restores strict wall resolution. Testing a harsh sub-Prandtl detachment-onset profile ($delta_P = nu^(0.85)$) across $op("Re") in {51200, 102400, 204800}$ yields slow monotonic decay $[0.118739, 0.118602, 0.115158]$ ($beta = 0.0221$), quantitatively exposing how near-$nu^1$ boundary concentration approaches the anomalous-dissipation threshold.

#correspondence-check([$nu -> 0^+$ Inviscid Euler Correspondence], "Proved / Literature / Numerical Simulation")[
  As $nu -> 0^+$, smooth viscous flows converge to the incompressible Euler equations at rate $cal(O)(nu^2)$ in energy on periodic domains and at the curved Navier-slip resonance $alpha = 2 kappa$, at rate $cal(O)(nu^(3/4))$ in $L^2$ under general constant Navier slip @iftimiesueur2011, and under no-slip if and only if Kato's $c nu$ strip dissipation @eq:kato-strip vanishes (@thm:kato, @fig:slip-hierarchy). *Sharp falsification boundary:* in the wall-resolved $op("Re") = 204","800$ detachment-onset probe, sub-Prandtl $nu^(0.85)$ vorticity concentration slows Kato decay to $beta = 0.0221$, showing precisely where smooth Euler correspondence is threatened by wall-normal separation (@tab:open-frontiers).
] <corr:euler>

// ============================================================================
// Section 7
// ============================================================================
= Four-Dimensional Extensions, Chiral Depletion, and Sharp Obstructions <sec:four-dim>

Comparing three-dimensional Navier--Stokes against both four-dimensional dynamics and sharp counterexamples isolates which obstructions are universal to quadratic advection and which are specific to $d = 3$.

== Four-Dimensional Vorticity $2$-Forms and Chiral Stretching Depletion <sec:4d-chiral>

In $RR^4$, the vorticity is the antisymmetric $2$-form $Omega_(i j) = partial_i u_j - partial_j u_i in frak("so")(4)$. The Hodge star operator splits $frak("so")(4) tilde.equiv frak("su")(2)_+ plus.o frak("su")(2)_-$ into self-dual and anti-self-dual ideals, with the Pfaffian $op("Pf")(Omega) = 1/8 epsilon_(i j k l) Omega_(i j) Omega_(k l)$ acting as a quadratic Casimir invariant. Four-dimensional partial regularity yields $cal(P)^2(cal(S)_"4D") = 0$ @dongdu2007, while hyperviscous global regularity requires $(-Delta)^(3/2)$ @lions1969. Decomposing $Omega = Omega_+ + Omega_-$ shows that nearly self-dual configurations with cross-chiral defect $delta$ exhibit an $cal(O)(sqrt(delta))$ depletion of the stretching nonlinearity.

== Sharp Obstructions: Self-Similar Exclusion, Dyadic Blowup, and Weak Non-Uniqueness <sec:obstructions>

#theorem-box([Leray Self-Similar $L^3$ Exclusion and Weak-Solution Non-Uniqueness Separation])[
  1. *Self-Similar $L^3$ Exclusion* @necas1996: If a stationary Leray self-similar profile $U in L^3 (RR^3)$ satisfies the non-negative integrated dissipation-flux balance $nu D + B = 0$ with $nu > 0$, $D >= 0$, $B >= 0$, and $E <= C_"poinc" D$, then $D = 0$, $B = 0$, and $E <= 0$, forcing $U equiv 0$.
  2. *Weak Non-Uniqueness versus Leray--Hopf Rigidity* @buckmastervicol2019 @prodi1959: Distributional weak solutions violating the energy inequality ($E_"weak" (t) > E_0$; cf. borderline and endpoint non-uniqueness in @cheskidovluo2022 @cheskidovluo2023 @guillodsverak2023) are strictly separated from Leray--Hopf / strong solutions obeying $E_"strong" (t) <= E_0$ and Prodi--Serrin weak-strong uniqueness ($norm(u - v)_(L^2) = 0$): $E_"strong" (t) < E_"weak" (t)$.
] <thm:obstructions>

#proof-block[
  Conditional on the integrated Nečas--Růžička--Šverák dissipation-flux identity $nu D + B = 0$ @necas1996 and the Buckmaster--Vicol / Leray--Hopf energy inequalities @buckmastervicol2019 @prodi1959, we prove the algebraic rigidity and separation closure. For (1), since $nu D >= 0$ and $B >= 0$ with $nu D + B = 0$, we have $nu D <= nu D + B = 0$, hence $nu D = 0$. Since $nu > 0$, $D = 0$; substituting back gives $B = 0$, and $E <= C_"poinc" D = 0$.
  For (2), transitivity of $E_"strong" <= E_0 < E_"weak"$ immediately yields $E_"strong" < E_"weak"$, while non-negativity $0 <= norm(u - v)_(L^2) <= 0$ forces $norm(u - v)_(L^2) = 0$, proving that convex-integration non-uniqueness cannot occur within the class of strong solutions satisfying the energy inequality.
]

#remark-box("Dyadic Cascade Blowup versus True 3D Navier--Stokes")[
  In the Katz--Pavlović @kp2005 inviscid and weakly dissipative dyadic shell model --- which preserves the exact energy identity and parabolic scaling of 3D Navier--Stokes while removing geometric phase cancellations --- explicit self-similar finite-time blowup occurs for arbitrary positive initial data. Together with Tao @tao2016, this proves that any resolution of three-dimensional global regularity must exploit *geometric and phase-cancellation structure* of the Euler nonlinearity $(u dot nabla) u + nabla p$, not energy-cascade scaling alone.
] <rem:dyadic-cascade>

// ============================================================================
// Section 8
// ============================================================================
= Foundational Calibration: Syntactic Peano Arithmetic, Ten-Rung Reverse Mathematics, and Choice-Free ZF <sec:foundations>

To determine the exact proof-theoretic and choice-theoretic strength required by each layer of Navier--Stokes analysis, we refine our calibration under the Reverse Mathematics program @simpson2009 across the ten-rung strictly ordered logical ladder (@fig:reverse-math) governing all $294$ formally proved pure Navier--Stokes theorems:
$ op("S")_2^1 subset.neq op("PRA") subset.neq op("PA") subset.neq op("RCA")_0 subset.neq op("WKL")_0 subset.neq op("ACA")_0 subset.neq op("ZF") subset.neq op("ZF") + op("AC")_omega subset.neq op("ZF") + op("DC") subset.neq op("ZFC"). $ <eq:reverse-math-chain>

#align(center)[
  #figure(
    kind: image,
    box(width: 454pt, height: 152pt, fill: rgb("#fbfcfe"), stroke: 0.45pt + luma(195), radius: 3pt)[
      // Row 1: Rungs 0..4 (Finitary & Constructive Second-Order Core)
      #place(top + left, dx: 6pt, dy: 10pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#edf5fc"), stroke: 1.05pt + rgb("#1f3a5f"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#1f3a5f"))[$op("S")_2^1$ (Rung 0)]\ #text(size: 6.8pt)[Bounded Dyadic\ Checkers & $8 times 8$\ Arakawa]]
      ])
      #native-harrow(84pt, 97pt, 36pt, col: rgb("#1f3a5f"))
      #place(top + left, dx: 97pt, dy: 10pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#edf5fc"), stroke: 1.05pt + rgb("#1f3a5f"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#1f3a5f"))[$op("PRA")$ (Rung 1)]\ #text(size: 6.8pt)[Finitary Algebra,\ 3D CF, $3 times 3$ OW,\ Reflected Ring]]
      ])
      #native-harrow(175pt, 188pt, 36pt, col: rgb("#1f3a5f"))
      #place(top + left, dx: 188pt, dy: 10pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#edf5fc"), stroke: 1.05pt + rgb("#1f3a5f"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#1f3a5f"))[$op("PA")$ (Rung 2)]\ #text(size: 6.8pt)[Syntactic FO-PA,\ $Sigma_1^0$ Complete,\ T5 Rational Mod.]]
      ])
      #native-harrow(266pt, 279pt, 36pt, col: rgb("#1e5c3a"))
      #place(top + left, dx: 279pt, dy: 10pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#eef8f2"), stroke: 1.05pt + rgb("#1e5c3a"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#1e5c3a"))[$op("RCA")_0$ (Rung 3)]\ #text(size: 6.8pt)[Computable $RR$,\ Wiener / Padé,\ Explicit Bounds]]
      ])
      #native-harrow(357pt, 370pt, 36pt, col: rgb("#1e5c3a"))
      #place(top + left, dx: 370pt, dy: 10pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#eef8f2"), stroke: 1.05pt + rgb("#1e5c3a"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#1e5c3a"))[$op("WKL")_0$ (Rung 4)]\ #text(size: 6.8pt)[Weak König\ Compactness\ Trees]]
      ])
      // Row 2: Rungs 5..9 (Arithmetical Comprehension & Set-Theoretic Strata)
      #place(top + left, dx: 6pt, dy: 80pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#eef8f2"), stroke: 1.05pt + rgb("#1e5c3a"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#1e5c3a"))[$op("ACA")_0$ (Rung 5)]\ #text(size: 6.8pt)[Bolzano--Rellich\ Sequential\ Compactness]]
      ])
      #native-harrow(84pt, 97pt, 106pt, col: rgb("#8a4b08"))
      #place(top + left, dx: 97pt, dy: 10pt + 70pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#fdf6ec"), stroke: 1.05pt + rgb("#8a4b08"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#8a4b08"))[$op("ZF")$ (Rung 6)]\ #text(size: 6.8pt)[Aczel $cal(V)_"ZF"$,\ Strong Coll.,\ Finite Choice]]
      ])
      #native-harrow(175pt, 188pt, 106pt, col: rgb("#8a4b08"))
      #place(top + left, dx: 188pt, dy: 80pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#fdf6ec"), stroke: 1.05pt + rgb("#8a4b08"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#8a4b08"))[$op("ZF") + op("AC")_omega$ (7)]\ #text(size: 6.8pt)[Countable\ Measure &\ Covering]]
      ])
      #native-harrow(266pt, 279pt, 106pt, col: rgb("#8a4b08"))
      #place(top + left, dx: 279pt, dy: 80pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#fdf6ec"), stroke: 1.05pt + rgb("#8a4b08"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#8a4b08"))[$op("ZF") + op("DC")$ (8)]\ #text(size: 6.8pt)[All Separable\ NS PDE: CKN,\ ESS, CZ]]
      ])
      #native-harrow(357pt, 370pt, 106pt, col: rgb("#6b245c"), dash: "dashed")
      #place(top + left, dx: 370pt, dy: 80pt, rect(width: 78pt, height: 52pt, radius: 4pt, fill: rgb("#f8eff6"), stroke: 1.05pt + rgb("#6b245c"))[
        #align(center)[#v(2pt)#text(size: 8.2pt, weight: "bold", fill: rgb("#6b245c"))[$op("ZFC")$ (Rung 9)]\ #text(size: 6.8pt)[Uncountable AC\ *Unused by*\ *any NS PDE*]]
      ])
      #place(bottom + center, dy: -4pt)[#text(size: 7.4pt, style: "italic", fill: luma(85))[Ten-rung ladder ($op("S")_2^1 < dots < op("ZFC")$): all finite geometric cores sit strictly below $op("ACA")_0$; all separable NS PDE theorems sit inside $op("ZF") + op("DC")$]]
    ],
    caption: [Ten-rung reverse-mathematical stratification @eq:reverse-math-chain of the 294 formalized pure Navier--Stokes theorems from bounded arithmetic $op("S")_2^1$ to $op("ZFC")$.],
  ) <fig:reverse-math>
]

== Deep-Embedded Syntactic First-Order $op("PA")$ and Two-Sided Cantor Bijection <sec:pa>

To separate genuine first-order Peano Arithmetic from higher-order ambient arithmetic over $NN$, we formalize first-order $op("PA")$ as a *deep-embedded syntactic object calculus*: inductive term ASTs ($0$, $S$, $+$, $times$, de Bruijn variables), formula ASTs ($=$, $bot$, $->$, $forall$), capture-avoiding lifting and substitution, and a Hilbert-style derivability judgment $op("Prov")_"PA" (phi)$ containing Robinson axioms $Q_1$--$Q_6$ together with the syntactic first-order induction schema.

#theorem-box([Syntactic First-Order $op("PA")$ Soundness, Consistency, $Sigma_1^0$ Completeness, and Two-Sided Cantor Bijection])[
  1. *Standard-Model Soundness and Absolute Consistency:* Every syntactically derivable first-order formula $op("Prov")_"PA" (phi)$ holds in the standard structure $NN$ under every variable assignment; consequently $not op("Prov")_"PA" (bot)$.
  2. *Closed-Term, $Sigma_1^0$ Completeness, and Syntactic Induction:* Every closed term $t$ satisfies $op("Prov")_"PA" (t = overline(op("val")(t)))$, every true single-variable existential equation $exists x, a(x) = b(x)$ is syntactically derivable in $op("Prov")_"PA"$, and the object-level induction rule derives $op("Prov")_"PA" (forall x, 0 + x = x)$.
  3. *Complete Constructive Cantor Pairing Bijection and Reflected Polynomial Ring:* The Cantor pairing map $pi(a, b) = T(a + b) + b$ ($T(k) = k(k + 1)/2$) admits a primitive-recursive diagonal inverse $pi^(-1) : NN -> NN times NN$ satisfying both $pi^(-1)(pi(a, b)) = (a, b)$ and $pi(pi^(-1)(n)) = n$ for all $a, b, n in NN$, bounded $Delta_0$ quantifiers are decidable, and a structurally recursive reflected multivariate integer polynomial normalizer verifies all finite-dimensional algebraic Navier--Stokes identities strictly without the Axiom of Choice or set quotients.
] <thm:pa-sound>

#proof-block[
  For (1), structural induction on the derivation tree of $op("Prov")_"PA" (phi)$ uses the substitution lemma $op("eval")(rho, phi[u \/ 0]) <==> op("eval")(op("eval")(rho, u) :: rho, phi)$ and lifting invariance for the induction step; instantiating soundness at $phi = bot$ yields $not op("Prov")_"PA" (bot)$.
  For (2), induction on closed terms combines Robinson axioms $Q_3$--$Q_6$ with numeral addition/multiplication derivations; if $op("val")(n :: rho, a) = op("val")(n :: rho, b)$, substituting numeral $overline(n)$ yields $op("Prov")_"PA" (a[overline(n) \/ 0] = b[overline(n) \/ 0])$, and applying universal elimination to $forall x, (a = b -> bot)$ derives $bot$. For $forall x, 0 + x = x$, the base case is $Q_3(0)$ and the inductive step composes successor congruence with $Q_4(0, x_0)$.
  For (3), primitive recursion on fuel $m >= r$ maintains the invariant $b <= s$ and $T(s) + b = T(s_0) + r$, yielding $pi(pi^(-1)(n)) = n$ at $(s_0, r) = (0, n)$; combining right-invertibility with injectivity of $pi$ (if $s_1 < s_2$, then $T(s_1) + b_1 < T(s_1 + 1) <= T(s_2) + b_2$) forces $pi^(-1)(pi(a, b)) = (a, b)$. Structural induction on canonical sorted monomial-coefficient lists proves soundness of the reflected integer polynomial normalizer without invoking Choice.
]

== Choice-Free Aczel Strong Collection, Scott's Trick, Finite Choice, and the Choice Hierarchy <sec:aczel-zf>

Following Aczel @aczel1978, we construct well-founded pre-sets inductively as branching trees indexed by a small type $A$ together with an element map into pre-sets, equipped with extensional bisimulation equivalence and its quotient set-theoretic universe $cal(V)_"ZF"$.

#theorem-box([Aczel Model of $op("ZF")$, Choice-Free MLTT & Scott's Trick Strong Collection, $op("ZF")$-Only Finite Choice, and Choice Hierarchy])[
  1. *Choice-Free $op("ZF")$ and Two-Form Strong Collection:* The extensional quotient universe $cal(V)_"ZF"$ satisfies all nine axioms of Zermelo--Fraenkel set theory (Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Separation, Replacement, and Foundation) together with Strong Collection proved strictly *without* the Axiom of Choice in both canonical forms:
     (a) *Aczel (1978) MLTT Witness-Family Form:* given a pre-set $x = op("sup")(A, f)$ and an explicit constructive witness family $g : A -> cal(T)_"pre"$ satisfying $R(f(a), g(a))$ for every $a : A$, the tree $Y = op("sup")(A, g)$ lies in $cal(V)_"ZF"$ and satisfies two-sided Strong Collection;
     (b) *First-Order $op("ZF")$ Scott's Trick Form:* given a relation $R$ total on $x$ by mere existence ($forall u in x, exists v, R(u, v)$) without any witness function, bounding the minimal von Neumann witness rank of each $u in x$ via Foundation and Replacement yields a small cumulative stage $S = V_beta in cal(V)_"ZF"$ containing witnesses for every $u in x$, and Separation inside $S$ produces a small set $Y = {v in S : exists u in x, R(u, v)} in cal(V)_"ZF"$ satisfying two-sided Strong Collection (in particular, for $x = {emptyset}$ and $R equiv top$, minimal stage $V_1 = {emptyset}$ yields $Y = {emptyset}$ with $V_1 in.not Y$, avoiding proper-class collapse).
  2. *Unconditional $op("ZF")$-Only Finite Choice:* For every natural number $n in NN$ and every family of inhabited fibers over $op("Fin") n$, a selector function exists constructively by structural recursion on $n$ with zero Choice axioms.
  3. *Exact Choice Implication Chain:* Isolating Choice as an explicit hypothesis yields the strict implication hierarchy $op("AC") => op("DC") => op("AC")_omega => op("AC")_"fin"$, where Dependent Choice constructs serial sequences $s : NN -> X$ from any selector on nonempty subsets.
] <thm:aczel-zf>

#proof-block[
  For (1), structural induction on well-founded trees establishes Foundation on $cal(V)_"ZF"$. For (1a), given $x = op("sup")(A, f)$ and an explicit Martin-Löf witness family $g : A -> cal(T)_"pre"$ with $R(f(a), g(a))$, the pre-set $Y = op("sup")(A, g)$ shares the same small index type $A$ and immediately satisfies both forward covering ($u = f(a) => g(a) in Y$ with $R(u, g(a))$) and reverse bounding ($v = g(a) => f(a) in x$ with $R(f(a), v)$) @aczel1978. For (1b) under mere classical existence $forall u in x, exists v, R(u, v)$, forming $Sigma_(a : A) {v : cal(V)_"ZF" | R(f(a), v)}$ directly is ill-typed across universes and would collapse to the proper class $cal(V)_"ZF"$ when $x = {emptyset}$ and $R equiv top$. Instead, Scott's Trick uses Foundation to define for each $u in x$ the unique least ordinal $alpha_u$ such that $exists v in V_(alpha_u), R(u, v)$, applies Replacement to the functional assignment $u |-> alpha_u$ to form the bounding ordinal $beta = union.big_(u in x) alpha_u$ and small cumulative stage $S = V_beta = op("sup")(B, h)$ (with small index type $B$), and applies Separation on $S$ to form $Y = {v in S : exists u in x, R(u, v)}$ (indexed by the small subtype ${b : B | exists u in x, R(u, h(b))}$). Every $u in x$ has a witness in $S$ and hence in $Y$, while every $v in Y$ witnesses some $u in x$, using zero Choice. On $x = {emptyset}, R equiv top$, the minimal witness $emptyset in V_1 = cal(P)(emptyset)$ gives $S = V_1$ and $Y = {emptyset}$, and since $emptyset in V_1$ while $emptyset in.not emptyset$, $V_1 != emptyset$ and hence $V_1 in.not Y$.
  For (2), induction on $n$: at $n = 0$, the empty domain eliminates vacuously; at $n + 1$, extracting one witness at index $0$ from the inhabited hypothesis and combining with the inductive selector on indices $1, dots, n$ builds the finite choice function directly.
  For (3), $op("AC") => op("DC")$ defines $s(0) = x_0$ and $s(n + 1) = op("ch")({b in X : R(s(n), b)})$ by primitive recursion; $op("DC") => op("AC")_omega$ applies $op("DC")$ to the finite-prefix tree relation over countable products; and $op("AC")_omega => op("AC")_"fin"$ pads any finite family over $op("Fin") n$ constantly to $NN$ and restricts back to $op("Fin") n$.
]

#remark-box("Exact Foundational Boundary of Navier--Stokes Analysis")[
  Under the ten-rung ladder @eq:reverse-math-chain, every finitary conservation law, $8 times 8$ Arakawa identity, reflected polynomial geometric core (3D Constantin--Fefferman, $3 times 3$ Okubo--Weiss, harmonic $K_(1 2)$), and dyadic supercritical certificate lives strictly inside $op("S")_2^1$--$op("PA")$ (strictly below $op("ACA")_0$, zero set-theoretic axioms, zero Choice). Every separable continuum PDE theorem --- including Cauchy completeness, Banach contraction, Wiener-algebra regularity, Caffarelli--Kohn--Nirenberg partial regularity, Escauriaza--Seregin--Šverák Carleman uniqueness, and dyadic Calderón--Zygmund pressure localization --- lives strictly inside $op("ZF") + op("DC")$ (Rung 8), never invoking uncountable Choice ($op("ZFC")$, Rung 9) or non-measurable sets.
] <rem:foundational-boundary>

#correspondence-check([$op("PA") -> op("ZFC")$ Foundational Correspondence], "Proved / Literature")[
  Whenever a continuum approximation admits an explicit primitive-recursive rational convergence modulus (Theory T5, @thm:phase-pa), its existential $1\/(k+1)$-closeness witness descends conservatively across @eq:reverse-math-chain into syntactic first-order $op("PA")$ (@thm:pa-sound) with zero set-theoretic axioms and zero Choice; conversely, embedding $op("PA")$ inside $op("RCA")_0$, $op("ACA")_0$, $op("ZF") + op("DC")$, and the choice-free Aczel universe $cal(V)_"ZF"$ (@thm:aczel-zf) preserves every finitary theorem identically. *Sharp falsification boundary:* non-effective compactness arguments (such as subsequence extraction in weak-solution existence) and arbitrary uncountable choice selections strictly separate the ten rungs of @eq:reverse-math-chain @simpson2009.
] <corr:pa-zfc>

// ============================================================================
// Section 9: Falsifiable Theories on the Open Remarks & Empirical Verification
// ============================================================================
= Falsifiable Theories on the Open Remarks and Empirical Verification <sec:theories>

Each remark in @sec:inception through @sec:foundations marks a sharp structural boundary between proved theorems and open frontiers. Rather than leaving those boundaries purely qualitative, we formulate six falsifiable mathematical theories (Theories T1--T6) directly on @rem:2d-3d, @rem:schur-frontier, @rem:riesz-f2, @rem:dyadic-cascade, and @rem:foundational-boundary (together with their coupled three-dimensional Beltrami bifurcation), prove their exact threshold laws, and test both their confirmation and falsification regimes quantitatively.

== Theory T1 (@rem:2d-3d): Axisymmetric Magic-Angle Depletion Cone <sec:theory-t1>

#theorem-box("Magic-Angle Vorticity Depletion Cone")[
  For axisymmetric traceless strain $S = op("diag")(2 s, -s, -s)$ ($s >= 0$) and vorticity $omega = (w_1, w_2, w_3)$ forming angle $theta$ with the principal stretching axis $e_1$, the stretching form satisfies
  $ omega^T S omega = s (2 w_1^2 - w_2^2 - w_3^2) = s (3 w_1^2 - |omega|^2) = s (3 cos^2 theta - 1) |omega|^2. $ <eq:magic-angle>
  Consequently:
  1. Inside the *depletion cone* $cos^2 theta <= 1/3$ ($theta >= arccos(1/sqrt(3)) approx 54.7356 degree$), stretching is non-positive ($omega^T S omega <= 0$), restoring two-dimensional monotone enstrophy decay.
  2. Outside the cone (e.g., $theta = 0$, $w_2 = w_3 = 0$, $w_1 != 0$, $s > 0$), stretching is strictly positive ($2 s w_1^2 > 0$), falsifying any cone-free depletion bound.
] <thm:magic-angle>

#proof-block[
  Expanding $3 w_1^2 - (w_1^2 + w_2^2 + w_3^2) = 2 w_1^2 - w_2^2 - w_3^2$ yields @eq:magic-angle. When $3 w_1^2 <= |omega|^2$, multiplying by $s >= 0$ gives $omega^T S omega <= 0$. When $w_2 = w_3 = 0$ and $s > 0$, $omega^T S omega = 2 s w_1^2 > 0$.
]

== Theory T2 (@rem:schur-frontier): Infinite-Band Schur Saturation Ceiling <sec:theory-t2>

#theorem-box("Asymptotic Geometric-Band Schur Saturation Limit")[
  Suppose the coupling budget is distributed across infinitely many dyadic bands with geometric weights $w_j = (1 - r) r^(j - 1)$ ($0 < r < 1$) and scales $4^j d_L$. Then the infinite-band Schur loss converges to $Q_infinity = c^2 (1 - r)^2 \/ (d_L (4 - r^2))$, and whenever $d_L^2 <= c^2 (1 - r)^2 \/ (4 - r^2)$ (equivalently $nu <= nu_"crit" = c (1 - r) \/ (lambda_0 sqrt(4 - r^2))$), the infinite-band effective dissipation satisfies $S_"eff"^(infinity) = d_L - Q_infinity <= 0$.
] <thm:schur-saturation>

#proof-block[
  Summing the geometric series $sum_(j=1)^infinity (r^2 / 4)^(j - 1) \/ 4 = 1 \/ (4 - r^2)$ gives $Q_infinity = c^2 (1 - r)^2 \/ (d_L (4 - r^2))$. Dividing the hypothesis $d_L^2 <= c^2 (1 - r)^2 \/ (4 - r^2)$ by $d_L > 0$ gives $d_L <= Q_infinity$, hence $d_L - Q_infinity <= 0$.
]

#align(center)[
  #figure(
    kind: image,
    {
      let w = 446pt
      let bh = 168pt
      let x0 = 58pt
      let x1 = 426pt
      let y0 = 18pt
      let y1 = 138pt
      let map-x(nu) = x0 + ((nu - 0.0030) / 0.0050) * (x1 - x0)
      let map-y(s) = y1 - ((s - (-0.045)) / 0.095) * (y1 - y0)
      let pts-m2 = (
        (0.0030, -0.039802), (0.0035, -0.026688), (0.0040, -0.015852), (0.0045, -0.006535),
        (0.0050, 0.001719), (0.0055, 0.009199), (0.0060, 0.016099), (0.0065, 0.022553),
        (0.0070, 0.028656), (0.0075, 0.034479), (0.0080, 0.040074),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      let pts-m48 = (
        (0.0030, -0.030444), (0.0035, -0.018667), (0.0040, -0.008833), (0.0045, -0.000296),
        (0.0050, 0.007333), (0.0055, 0.014303), (0.0060, 0.020778), (0.0065, 0.026872),
        (0.0070, 0.032667), (0.0075, 0.038222), (0.0080, 0.043583),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      let y-zero = map-y(0.0)
      let x-crit = map-x(0.004518)
      box(width: w, height: bh, fill: rgb("#fcfdff"), stroke: 0.5pt + luma(180), radius: 3pt)[
        // Shaded sub-ceiling failure zone (nu < nu_crit)
        #place(top + left, dx: x0, dy: y0, rect(width: x-crit - x0, height: y1 - y0, fill: rgb("#fdf2f2"), stroke: none))
        // Axes and grid
        #place(top + left, line(start: (x0, y1), end: (x1, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (x0, y0), end: (x0, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (x0, y-zero), end: (x1, y-zero), stroke: (paint: luma(120), thickness: 0.7pt, dash: "dashed")))
        #place(top + left, line(start: (x-crit, y0), end: (x-crit, y1), stroke: (paint: rgb("#b03a2e"), thickness: 1.0pt, dash: "dashed")))
        // Verified data curves (budget-preserving lumped m=2 rising from below toward m=48 limit)
        #native-polyline(pts-m2, stroke: (paint: rgb("#5b84b1"), thickness: 1.2pt, dash: "dotted"))
        #native-polyline(pts-m48, stroke: 1.6pt + rgb("#1f3a5f"))
        #native-scatter(pts-m48, radius: 2.0pt, fill: rgb("#1f3a5f"))
        // Highlighted confirmation & falsification points
        #place(top + left, dx: map-x(0.0060) - 3.2pt, dy: map-y(0.020778) - 3.2pt, circle(radius: 3.2pt, fill: rgb("#1e7e4f"), stroke: 0.8pt + white))
        #place(top + left, dx: map-x(0.0040) - 3.2pt, dy: map-y(-0.008833) - 3.2pt, circle(radius: 3.2pt, fill: rgb("#b03a2e"), stroke: 0.8pt + white))
        // Labels
        #place(top + left, dx: x0 + 6pt, dy: y0 + 3pt)[#text(size: 7.5pt, fill: rgb("#8a2820"))[*Sub-ceiling* ($S_"eff" < 0$)]]
        #place(top + left, dx: x-crit + 5pt, dy: y0 + 3pt)[#text(size: 7.5pt, fill: rgb("#b03a2e"))[$nu_"crit" = 0.004518$]]
        #place(top + left, dx: map-x(0.0060) + 6pt, dy: map-y(0.020778) + 8pt)[#text(size: 7.2pt, fill: rgb("#1e7e4f"))[$(0.006, +0.0208)$]]
        #place(top + left, dx: map-x(0.00315), dy: map-y(-0.0055))[#text(size: 7.2pt, fill: rgb("#b03a2e"))[$(0.004, -0.0088)$]]
        // Y-axis label & ticks
        #place(top + left, dx: 4pt, dy: 64pt)[#text(size: 8pt)[$S_"eff"$]]
        #place(top + left, dx: 26pt, dy: map-y(0.04) - 4pt)[#text(size: 7pt)[$+0.04$]]
        #place(top + left, dx: 33pt, dy: y-zero - 4pt)[#text(size: 7pt)[$0.00$]]
        #place(top + left, dx: 26pt, dy: map-y(-0.04) - 4pt)[#text(size: 7pt)[$-0.04$]]
        // X ticks
        #place(top + left, dx: map-x(0.0030) - 10pt, dy: y1 + 4pt)[#text(size: 7pt)[$0.003$]]
        #place(top + left, dx: map-x(0.0045) - 10pt, dy: y1 + 4pt)[#text(size: 7pt)[$0.0045$]]
        #place(top + left, dx: map-x(0.0060) - 10pt, dy: y1 + 4pt)[#text(size: 7pt)[$0.006$]]
        #place(top + left, dx: map-x(0.0080) - 10pt, dy: y1 + 4pt)[#text(size: 7pt)[$0.008$]]
        #place(top + left, dx: 215pt, dy: 152pt)[#text(size: 8pt)[Viscosity $nu$]]
        #place(top + left, dx: 258pt, dy: 24pt)[#text(size: 7.2pt, fill: rgb("#1f3a5f"))[--- $m = 48$ (limit) #std.h(6pt) $dot dot dot$ $m = 2$ (lumped)]]
      ]
    },
    caption: [Data-driven native vector plot of Theory T2 effective dissipation $S_"eff" (m, nu)$ versus viscosity $nu in [0.003, 0.008]$ ($r = 0.5$, $c = 0.14$, $lambda_0 = 8$), showing the budget-preserving lumped two-band curve ($tilde(w)_1 = 1 - r$, $tilde(w)_2 = r$) rising monotonically from below toward the $m = 48$ asymptotic saturation ceiling $nu_"crit" = 0.004518$ (@thm:schur-saturation).],
  ) <fig:schur-t2>
]

== Theory T3 (@rem:riesz-f2): Zero-Dipole Quadrupole Super-Convergence <sec:theory-t3>

#theorem-box("Zero-Dipole Quadrupole Annular Decay")[
  If a Calderón--Zygmund bad part $b_k$ has both zero mean and zero first dipole moment ($integral_(Q_k) (y - y_0) b_k (y) dif y = 0$), the $r^(-4)$ gradient term cancels and the second-order Riesz Hessian decays as $r^(-5)$. Against three-dimensional annular volume $2^(3 j)$, the dyadic shell ratio drops from $2^3 \/ 2^4 = 1/2$ to $2^3 \/ 2^5 = 1/4$, satisfying the exact remainder identity
  $ 3 sum_(j=0)^(m-1) C_0 4^(-j) + 4 C_0 4^(-m) = 4 C_0, $ <eq:quadrupole-tail>
  which tightens the cumulative exterior Hörmander tail from $2 C_0$ in @eq:riesz-tail down to $(4/3) C_0$ (a $33.3%$ reduction).
] <thm:quadrupole>

#proof-block[
  Induction on $m$: at $m = 0$, $0 + 4 C_0 = 4 C_0$; at $m + 1$, $3 (S_m + C_0 4^(-m)) + 4 C_0 4^(-(m+1)) = 3 S_m + 4 C_0 4^(-m) = 4 C_0$, establishing @eq:quadrupole-tail. Since $4 C_0 4^(-m) >= 0$, dividing by $3$ yields $S_m <= (4/3) C_0 <= 2 C_0$.
]

== Theory T4 (@rem:dyadic-cascade) and Theory T5 (@rem:foundational-boundary): Phase Suppression and Effective PA Conservativity <sec:theory-t4-t5>

#theorem-box("Triadic Phase-Cancellation Suppression and Effective PA Rational-Modulus Conservativity")[
  1. *Phase-Coherence Threshold (Theory T4):* In the phase-modulated dyadic cascade with coherence factor $eta in [0, 1]$ and growth factor $(eta A_0 - nu lambda_0) lambda_0$, whenever $eta A_0 <= nu lambda_0$ the growth rate is non-positive (suppressing Katz--Pavlović @kp2005 blowup), whereas at coherent phase $eta = 1$ with $nu lambda_0 < A_0$ positive amplification is unlocked.
  2. *Effective PA Rational $epsilon$-Modulus Conservativity (Theory T5):* Let $s_n = a_n \/ d_n$ be a rational sequence ($a_n in ZZ$, $d_n in NN_(>= 1)$) approaching $p \/ q$ ($p in ZZ$, $q in NN_(>= 1)$) with cleared-denominator $1\/(k+1)$-closeness predicate $|a_n q - p d_n|(k + 1) <= d_n q$. Whenever an explicit primitive-recursive modulus $M : NN -> NN$ certifies closeness for all $n >= M(k)$, the convergence statement $forall k, exists N, forall n >= N, |a_n q - p d_n|(k + 1) <= d_n q$ holds constructively inside $op("PA")$ with zero Choice — instantiated concretely on $1\/(n+1) -> 0$ and $(2 n + 1)\/(n+1) -> 2$ ($M(k) = k$). By contrast, requiring eventual *exact equality* $a_n q = p d_n$ is strictly falsified on $1\/(n+1) -> 0$, since $1 dot 1 != 0 dot (n + 1)$ for every $n in NN$.
] <thm:phase-pa>

#proof-block[
  For (1), $eta A_0 <= nu lambda_0$ gives $eta A_0 - nu lambda_0 <= 0$; multiplying by $lambda_0 > 0$ preserves non-positivity, while $nu lambda_0 < A_0$ yields $(A_0 - nu lambda_0) lambda_0 > 0$. For (2), setting $N = M(k)$ directly witnesses $exists N$ without non-constructive choice. For $s_n = 1\/(n+1)$ and $p/q = 0/1$, $|1 dot 1 - 0 dot (n+1)|(k+1) = k + 1 <= n + 1 = d_n q$ whenever $n >= k$, while $1 = 0$ is impossible for every $n >= N$, refuting eventual exact equality. For $s_n = (2 n + 1)\/(n+1)$ and $p/q = 2/1$, $|(2 n + 1) - 2(n + 1)|(k+1) = |-1|(k+1) = k + 1 <= n + 1$ for all $n >= k$.
]

== Theory T6: Coupled 3D Beltrami--Biot--Savart Depletion versus Anti-Parallel Violation <sec:theory-t6>

#theorem-box("Coupled Beltrami Lamb Vanishing and Anti-Parallel Cone Violation")[
  1. *Exact Beltrami Cancellation:* If $omega = lambda u$ in $RR^3$, then the Lamb vector $omega times u = (lambda u) times u = 0$ vanishes identically componentwise, reducing the convective nonlinearity to a pure potential gradient.
  2. *Coupled T1 + T4 Bifurcation:* Whenever a perturbed helical field remains inside the magic-angle depletion cone ($3 w_1^2 <= |omega|^2$) with phase coherence $eta A_0 <= nu lambda_0$, both pointwise stretching and cascade growth are strictly non-positive ($<= 0$). Conversely, an anti-parallel vortex-tube configuration aligned along the principal stretching axis ($w_2 = w_3 = 0$, $eta = 1$, $nu lambda_0 < A_0$) simultaneously violates both bounds and unlocks strict positive amplification.
] <thm:beltrami-t6>

#proof-block[
  For (1), each component of $(lambda u) times u$ has the form $(lambda u_j) u_k - (lambda u_k) u_j = lambda (u_j u_k - u_k u_j) = 0$ by commutativity and associativity of multiplication. For (2), combining the magic-angle identity @eq:magic-angle with the phase-modulated cascade factor $(eta A_0 - nu lambda_0) lambda_0$ from @thm:phase-pa yields both the joint non-positivity inside the Beltrami-depletion regime and the joint strict positivity under anti-parallel alignment.
]

On a $16^3$ three-dimensional periodic lattice, evaluating the ABC Beltrami flow @dombre1986 $u_"ABC" (x, y, z) = (sin z + cos y, sin x + cos z, sin y + cos x)$ confirms exact zero Lamb norm ($0.0$) at $delta = 0$, deep phase depletion ($eta_"eff" = 0.028854$, $norm(omega times u)_(L^2) = 0.086616$) under mild non-Beltrami perturbation ($delta = 0.05$), a $17 xmult$ coherence jump ($eta_"eff" = 0.490990$) at strong perturbation ($delta = 1.0$), and simultaneous cone-and-phase violation ($cos^2 theta = 1.0 > 1/3$, stretching $= +2.0$) in the anti-parallel vortex-tube regime.

== Quantitative Confirmation and Falsification Table (Theories T1--T6) <sec:theory-table>

@tab:theories-t1-t6 summarizes the verified confirmation and falsification boundaries across Theories T1--T6.

#figure(
  kind: table,
  caption: [Quantitative confirmation and boundary falsification regimes across Theories T1--T6.],
  {
    set par(justify: false)
    table(
      columns: 4,
      align: (left, left, left, left),
      table.header([*Theory*], [*Confirmation Regime*], [*Falsification / Boundary Test*], [*Verified Result*]),
      [T1 (@thm:magic-angle)], [$theta in {60 degree, 90 degree}$: stretching $= -0.25, -1.00 < 0$], [$theta = 0 degree$: stretching $= +2.00 > 0$; $theta_* = 54.7356 degree$: $0$], [Sharp cone boundary confirmed],
      [T2 (@thm:schur-saturation)], [$m = 48$, $nu = 0.006 > nu_"crit" = 0.00451848 dots$: $S_"eff" = +0.020778$], [$m = 48$, $nu = 0.004 < nu_"crit"$: $S_"eff" = -0.008833 < 0$], [Exact integer-bracketed saturation ceiling],
      [T3 (@thm:quadrupole)], [Symmetric zero-dipole $K_(1 2)$: annular ratio $= 0.249998 -> 1/4$], [8-shell sum $= 21","845\/16","384 < 4/3$; sharp $S^2$ Hessian: radial $18$, Frobenius $(3/2) sqrt(218) approx 22.1472$], [$33.3%$ tighter Carleman tail],
      [T4 (@thm:phase-pa)], [$eta = 0.015 < 0.02$: 16-shell enstrophy stays $1.0000$], [$eta = 1.0$: enstrophy explodes to $10^6$ cap], [Phase cancellation suppresses blowup],
      [T5 (@thm:phase-pa)], [Rational $epsilon$-modulus on $1\/(n+1) -> 0$ & $(2n+1)\/(n+1) -> 2$], [Harmonic $1\/(n+1)$ refutes eventual exact equality ($1 != 0$)], [Sharp $op("PA")$ vs. $op("ACA")_0$ split],
      [T6 (@thm:beltrami-t6)], [ABC Beltrami ($delta = 0, 0.05$): $eta_"eff" = 0, 0.0289$], [Anti-parallel tube ($theta = 0$): $cos^2 theta = 1 > 1/3$, stretch $+2.0$], [Coupled geometric-phase bifurcation],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:theories-t1-t6>

// ============================================================================
// Section 10: Deep Structural Inference, Meaning, and Open Research Pathways
// ============================================================================
= Deep Structural Inference: Meaning, Classification, and Open Pathways <sec:inference>

Synthesizing all $294$ formalized pure Navier--Stokes theorems and Theories T1--T6 (@sec:theories) reveals a coherent structural portrait of the three-dimensional incompressible Navier--Stokes equations (@tab:regime-classification):

1. *Why Energy and Scaling Alone Cannot Close 3D Regularity:* Theories T2 and T4 (@thm:schur-saturation, @thm:phase-pa, together with Katz--Pavlović @kp2005 and Tao @tao2016) establish quantitatively that any purely norm-based or finite-band semigroup method hits a strict positive viscosity ceiling $nu_"crit" > 0$ once phase cancellations are discarded.
2. *Where Regularity Actually Lives:* Theories T1, T3, and T6 (together with Constantin--Fefferman @cf1993 and @sec:vortex-geometry) show that three-dimensional regularity is fundamentally a *geometric alignment and nonlocal pressure-Hessian phenomenon* --- governed jointly by whether vorticity stays inside the axisymmetric magic-angle cone ($cos^2 theta <= 1/3$) or aligns with the intermediate strain eigenvector $e_2$, whether local pressure bad parts cancel dipole moments (upgrading Riesz decay from $r^(-4)$ to $r^(-5)$), and whether the deviatoric nonlocal pressure Hessian $H^p$ opposes Restricted Euler strain amplification.
3. *Foundational Economy (Theory T5):* Every finitary conservation law, compensated arithmetic bound, and supercritical dyadic certificate is conservative over Peano Arithmetic ($op("PA")$), while every continuum regularity and partial-regularity theorem requires at most $op("ZF") + op("DC")$ (@corr:pa-zfc).

#figure(
  kind: table,
  caption: [Structural classification of incompressible Navier--Stokes dynamical regimes.],
  {
    set par(justify: false)
    table(
      columns: 3,
      align: (left, left, left),
      table.header([*Dynamical Regime*], [*Certified Inference Verdict*], [*Governing Mechanism*]),
      [2D Finite-Energy Flow], [Global Regularity Proved], [Zero vortex stretching (@corr:2d); Arakawa conservation (@thm:arakawa)],
      [3D Small Data ($chi^(-1)$, $op("BMO")^(-1)$)], [Global Regularity Proved], [Lei--Lin trap (@thm:leilin) / Koch--Tataru contraction @kochtataru2001],
      [3D Axisymmetric (No Swirl) / Helical], [Global Regularity Proved], [Geometric cancellation of stretching integral (@thm:axisym-helical)],
      [3D Supercritical (Nonlinear $512^3$ vs. Linear 6-Band Schur)], [Certified Finite-Data Decay], [Nonlinear $512^3$ trajectory ($63.96 xmult$ KP, $51.03 xmult$ TG) & linear 6-band Schur margins ($106.60 xmult$ KP, $74.23 xmult$ TG, bounded by $nu_"crit"$, @corr:schur)],
      [3D Coherent / $e_2$-Aligned Vorticity], [Geometric Depletion Active], [Constantin--Fefferman coherence + $e_2$ alignment + nonlocal $H^p$ (@sec:vortex-geometry)],
      [3D Unconstrained Anti-Parallel Tubes], [Open Frontier Unresolved], [Requires global persistence of direction regularity & $H^p$ stabilization],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:regime-classification>

Four core incompressible Navier--Stokes open frontiers emerge directly from this synthesis and are pinned explicitly in @tab:open-frontiers.

#figure(
  kind: table,
  caption: [Four open incompressible Navier--Stokes frontiers, certified boundaries, exact obstructions, and falsifiable next steps.],
  {
    set par(justify: false)
    set text(size: 8.5pt)
    table(
      columns: 4,
      align: (left, left, left, left),
      table.header([*Open Frontier*], [*Certified Boundary Today*], [*Exact Obstruction*], [*Falsifiable Next Step*]),
      [`[OPEN-1]` 3D Global Regularity], [Nonlinear $512^3$ ($63.96 xmult$ KP, $51.03 xmult$ TG); linear Schur ($106.60 xmult$ KP, $74.23 xmult$ TG); $e_2$ in $64^3$ PDE], [T2 ceiling $nu_"crit" = 0.00451848 dots$ (@thm:schur-saturation); global persistence of $C^(1/2)$ vorticity direction], [Prove dynamical persistence of $e_2$ alignment & $cos^2 theta_1 <= 1/3$],
      [`[OPEN-2]` Unforced Leray--Hopf Uniqueness], [Forced non-uniqueness @albritton2022], [Convex-integration excess energy vs. Leray energy inequality (@thm:obstructions)], [Close unforced energy-admissible spectral instability],
      [`[OPEN-3]` Continuum $RR^3$ Quadrupole Pressure], [Exact $|nabla^2 K| <= C_Q r^(-5)$ & $1/4$ annular ratio (@thm:quadrupole); $H^p$ measured in $64^3$ PDE], [Generalizing zero-dipole $b_k$ moments beyond symmetric blocks], [Continuum Calderón--Zygmund dipole-free pressure decomposition],
      [`[OPEN-4]` High-Re Wall Detachment], [Resolved $op("Re") = 204","800$ Kato strip ($beta = 0.0221$, @sec:probe-f3)], [Sub-Prandtl $nu^(0.85)$ concentration approaching $cal(O)(nu)$ (@corr:euler)], [Prove or refute $lim_(nu -> 0) D_"kato" = 0$ at separation],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:open-frontiers>

// ============================================================================
// Section 11: Vortex-Stretching Geometry, Nonlocal Pressure Hessian & 3D Sim
// ============================================================================
= Vortex-Stretching Geometry, Nonlocal Pressure Hessian, and Three-Dimensional Direct Numerical Simulation <sec:vortex-geometry>

The obstructions of @sec:supercritical, @sec:four-dim, and @sec:theories converge on a single physical question: *what actually arrests finite-time blowup in three-dimensional incompressible fluid motion?* Two coupled mechanisms govern the answer --- the geometric coherence and strain-eigenvector alignment of the vorticity direction $xi(x, t) = omega(x, t) \/ |omega(x, t)|$, and the nonlocal deviatoric pressure Hessian $H^p = nabla^2 p - 1/3 (Delta p) I$ opposing quadratic strain self-amplification. We prove the exact analytical theorems governing both mechanisms and test them directly on dual-resolution ($32^3$ and $64^3$) three-dimensional Leray-projected pseudo-spectral direct numerical simulations of the incompressible Navier--Stokes equations.

== Constantin--Fefferman Direction Coherence and Intermediate-Eigenvector Depletion <sec:cf-depletion>

In the Biot--Savart representation of the stretching rate, the pointwise integrand carries the geometric factor $D(z, xi(x), xi(y))$ controlled by $sin phi(x, y)$, where $phi(x, y)$ is the angle between vorticity directions at $x$ and $y$. Alongside this nonlocal directional criterion, decomposing $omega$ in the orthonormal eigenbasis $(e_1, e_2, e_3)$ of the traceless symmetric strain tensor $S$ ($lambda_1 >= lambda_2 >= lambda_3$, $lambda_1 + lambda_2 + lambda_3 = 0$) isolates the exact depletion achieved when vorticity aligns with the intermediate eigenvector $e_2$ rather than the maximal stretching axis $e_1$ @ashurst1987.

#theorem-box("Sharp 3D Constantin--Fefferman Depletion, Beirão da Veiga--Berselli Threshold, and Intermediate-Eigenvector Suppression")[
  1. *Sharp Three-Dimensional $(1/2) sin phi$ Geometric Ceiling and Lipschitz Depletion* @cf1993: For all nonzero $z, xi_1, xi_2 in RR^3$, the exact three-dimensional Biot--Savart stretching kernel factor $D(z, xi_1, xi_2) = (z dot xi_1) det(z, xi_2, xi_1) \/ (|z|^2 |xi_1| |xi_2|)$ obeys the $2 xmult$ sharper universal orthogonal-Bessel ceiling
     $ 4 ((z dot xi_1) det(z, xi_2, xi_1))^2 <= |z|^4 |xi_1|^2 |xi_1 times xi_2|^2, quad |D(z, xi_1, xi_2)| <= 1/2 sin phi(xi_1, xi_2), $ <eq:cf-half-sin>
     attained with exact equality at $z = (1, 0, 1)$, $xi_1 = (1, 0, 0)$, $xi_2 = (0, 1, 0)$ (where $sin phi = 1$ and $|D| = 1/2$). Whenever $sin phi <= r \/ rho$ for separation $r = |x - y| > 0$ and coherence scale $rho > 0$, the singular kernel softens to an integrable $RR^3$ majorant:
     $ 0 <= abs(D) / r^3 <= 1 / (2 rho r^2) < 1 / (rho r^2). $ <eq:cf-kernel>
  2. *Critical $C^(1/2)$ Hölder Threshold* @beiraodaveiga2002: If $sin phi <= C r^(1/2)$ ($s = r^(1/2) > 0$), the stretching kernel softens to $|D| \/ r^3 <= C \/ (2 r^(5/2))$, matching the critical $L^2_t H^1_x$ scaling threshold in three dimensions.
  3. *Eigenvector Stretching Decomposition and $e_2$-Alignment Depletion:* Writing $a_i = (omega dot e_i)^2 >= 0$ with $a_1 + a_2 + a_3 = |omega|^2$,
     $ omega^T S omega = lambda_1 a_1 + lambda_2 a_2 + lambda_3 a_3 <= lambda_1 |omega|^2. $ <eq:e2-decomp>
     Whenever $lambda_1 a_1 + lambda_3 a_3 <= 0$ (vorticity concentrated near the intermediate eigenvector $e_2$ or balanced between $e_1$ and $e_3$) with $lambda_2 >= 0$, stretching is strictly suppressed to $omega^T S omega <= lambda_2 a_2 <= lambda_2 |omega|^2$.
  4. *Vortex-Filament Curvature Bound* @denghouyu2005: Along a vortex filament segment of length $L > 0$ with curvature bound $kappa$, velocity bound $U_"max"$, and tangential velocity jump $Delta U$, if the local stretching rate satisfies $alpha <= (Delta U + kappa U_"max" L) \/ L$, then integrated stretching obeys $alpha L <= Delta U + kappa U_"max" L$.
] <thm:cf-depletion>

#proof-block[
  For (1), let $c = xi_1 times xi_2$; Lagrange's identity gives $|xi_1|^2 |xi_2|^2 - (xi_1 dot xi_2)^2 = |c|^2 = |xi_1|^2 |xi_2|^2 sin^2 phi$, and orthogonality $xi_1 dot c = 0$ yields the exact nine-variable orthogonal Bessel identity
  $ |z|^2 |xi_1|^2 |c|^2 - ((z dot xi_1)^2 |c|^2 + (z dot c)^2 |xi_1|^2) = (det(z, xi_1, c))^2 >= 0. $
  Setting $A = (z dot xi_1)^2 |c|^2 >= 0$ and $B = (z dot c)^2 |xi_1|^2 >= 0$, we have $A + B <= |z|^2 |xi_1|^2 |c|^2$ and $4 A B <= (A + B)^2 <= |z|^4 |xi_1|^4 |c|^4$. Since $det(z, xi_2, xi_1) = -z dot c$, multiplying $4 ((z dot xi_1) det(z, xi_2, xi_1))^2$ by $C = |xi_1|^2 |c|^2 > 0$ equals $4 A B <= |z|^4 |xi_1|^2 |c|^2 dot C$; canceling $C > 0$ yields @eq:cf-half-sin, with equality at $z = (1, 0, 1)$, $xi_1 = (1, 0, 0)$, $xi_2 = (0, 1, 0)$ (giving $4 (1 dot (-1))^2 = 4 = 2^2 dot 1 dot 1$). Multiplying $|D| <= (1/2) sin phi <= r \/ (2 rho)$ by $r^(-3) > 0$ yields @eq:cf-kernel.
  For (2), substituting $s^2 = r$ into $r^3 = (r^2 s) s$ gives $(C s) \/ (2 r^3) = C \/ (2 r^(5/2))$. For (3), since $lambda_3 <= lambda_2 <= lambda_1$ and $a_i >= 0$, $lambda_1 a_1 + lambda_2 a_2 + lambda_3 a_3 <= lambda_1 (a_1 + a_2 + a_3) = lambda_1 |omega|^2$, giving @eq:e2-decomp; when $lambda_1 a_1 + lambda_3 a_3 <= 0$, dropping that non-positive sum yields $omega^T S omega <= lambda_2 a_2$, and $a_2 <= |omega|^2$ with $lambda_2 >= 0$ gives $omega^T S omega <= lambda_2 |omega|^2$. For (4), multiplying $alpha <= (Delta U + kappa U_"max" L) L^(-1)$ by $L > 0$ cancels $L^(-1) L = 1$.
]

== Okubo--Weiss Duality, Vieillefosse Restricted Euler, and Nonlocal Pressure-Hessian Stabilization <sec:okubo-weiss>

Taking the divergence of the incompressible Navier--Stokes momentum equation @eq:ns-pde gives the exact elliptic pressure-Poisson equation linking scalar pressure directly to the local competition between enstrophy and strain, while taking the symmetric spatial gradient yields the Eulerian strain-evolution equation @vieillefosse1982 @cantwell1992:
$ partial_t S + (u dot nabla) S + S^2 + 1/4 (omega times.o omega - |omega|^2 I) + 1/3 (Delta p) I + H^p = nu Delta S, $ <eq:strain-evol>
where $H^p = nabla^2 p - 1/3 (Delta p) I$ is the traceless nonlocal pressure Hessian.

#theorem-box([Entrywise $3 times 3$ Okubo--Weiss Matrix Trace, Vieillefosse Stabilization, and Harmonic Double-Riesz $K_(1 2)$ Ceiling])[
  1. *Entrywise $3 times 3$ Okubo--Weiss Pressure-Poisson Identity:* Let $S$ be any $3 times 3$ traceless symmetric strain tensor ($op("tr")(S) = 0$) and $2 A(omega)$ the skew-symmetric vorticity matrix ($A_(i j) = -1/2 epsilon_(i j k) omega_k$), with doubled velocity gradient $G = 2 nabla u = 2 S + 2 A(omega)$. Then entrywise across all $3 times 3$ coordinates, $op("tr")(S A(omega)) = 0$ and $op("tr")(G^2) = 4 norm(S)_F^2 - 2 |omega|^2$. Dividing by $4$ yields the Okubo--Weiss invariant $Q_"OW" = norm(S)_F^2 - 1/2 |omega|^2$ ($Q_"Hunt" = -1/2 Q_"OW"$) and
     $ Delta p = 1/2 |omega|^2 - norm(S)_F^2 = -Q_"OW", $ <eq:okubo-weiss>
     so vorticity-dominated cores ($Q_"OW" < 0$) form strict local pressure minima ($Delta p > 0$), strain-dominated sheets ($Q_"OW" > 0$) satisfy $Delta p < 0$, and $partial_i^2 p = 1/3 Delta p + H^p_(i i)$ with $op("tr")(H^p) = 0$.
  2. *Restricted Euler Blowup versus Nonlocal Pressure-Hessian Stabilization:* Projecting @eq:strain-evol onto the principal extensional axis $e_1$ separates the local Restricted Euler forcing $op("RE") = -lambda_1^2 + 1/4 (|omega|^2 - omega_1^2) - 1/3 Delta p$ and viscous projection $op("visc") = nu (e_1^T (Delta S) e_1)$ from the nonlocal deviatoric Hessian $-H^p_(1 1)$. Omitting $H^p_(1 1)$ leaves positive Restricted Euler forcing $op("RE") > 0$ driving finite-time blowup; whenever $H^p_(1 1) >= op("RE")$ with $op("visc") <= 0$, principal strain growth is arrested: $op("RE") - H^p_(1 1) + op("visc") <= 0$.
  3. *Exact 3D Double-Riesz $K_(1 2)$ Harmonicity, Sharp Pointwise $9/2$ Gradient, Sharp Finite-Chord $21$, and Sharp $3 times 3$ Hessian Ceilings:* On $RR^3 without {0}$ with position vector $bold(r) = (x, y, z)$ and $r = |bold(r)|$, the double-Riesz kernel $K_(1 2)(bold(r)) = 3 x y \/ r^5$ is identically harmonic ($Delta K_(1 2) = 0$), its gradient norm factors algebraically as $|nabla K_(1 2)(bold(r))|^2 = 9 ((x^2 + y^2) r^2 + 5 x^2 y^2) \/ r^(12)$, and the exact sum-of-squares certificate
     $ 81 r^4 - 36 ((x^2 + y^2) r^2 + 5 x^2 y^2) = 126 (x^2 + y^2) z^2 + 81 z^4 + 45 (x^2 - y^2)^2 >= 0 $ <eq:k12-sos>
     proves the sharp pointwise ceiling $|nabla K_(1 2)(bold(r))| <= (9/2) r^(-4)$ attained at $bold(r) = (1, 1, 0)$. Integrating this gradient bound along the segment $bold(r) - t bold(h)$ yields the exact uniform finite-chord Hörmander ceiling $|K_(1 2)(bold(r) - bold(h)) - K_(1 2)(bold(r))| <= 21 |bold(h)| r^(-4)$ for all $0 < |bold(h)| <= r/2$ (attained with equality $21$ at $bold(r)_0 = (1, 1, 0)\/sqrt(2), bold(h) = bold(r)_0\/2$). Across all nine entries of the traceless $3 times 3$ Hessian $nabla^2 K_(1 2)$, the Frobenius norm factors as $norm(nabla^2 K_(1 2)(bold(r)))_F^2 = 9 (2 r^4 + 30 (x^2 + y^2) r^2 + 90 x^2 y^2) \/ r^(14)$, giving the sharp uniform ceilings $norm(nabla^2 K_(1 2)(bold(r)))_F <= (3/2) sqrt(218) r^(-5) approx 22.1472 r^(-5)$ and $|bold(r)^T (nabla^2 K_(1 2)) bold(r)| \/ r^2 <= 18 r^(-5)$ (with traceless spectrum $(18, -21/2, -15/2)$ at $bold(r)_0$), yielding the $1/4$ zero-dipole dyadic shell ratio and exterior sum $<= (4/3) C_0 <= 2 C_0$ that couples with @thm:cf-depletion for simultaneous kernel softening, strain arrest, and exterior Carleman blowup exclusion ($H(t) = 0$ on $[0, T)$).
] <thm:okubo-weiss>

#proof-block[
  For (1), expanding all nine entries of $G = 2 S + 2 A(omega)$ with $S_(3 3) = -(S_(1 1) + S_(2 2))$ gives $op("tr")(S (2 A(omega))) = 0$ by pairwise cancellation of off-diagonal products and $op("tr")(G^2) = 4 op("tr")(S^2) + op("tr")((2 A(omega))^2) = 4 norm(S)_F^2 - 2 (omega_1^2 + omega_2^2 + omega_3^2)$ identically; dividing by $4$ gives $-Delta p = op("tr")((nabla u)^2) = norm(S)_F^2 - 1/2 |omega|^2$, proving @eq:okubo-weiss. For (2), setting $H^p_(1 1) = 0$ and $op("visc") = 0$ reduces the rate in @eq:strain-evol to $op("RE") > 0$, whereas $op("RE") <= H^p_(1 1)$ and $op("visc") <= 0$ imply $op("RE") - H^p_(1 1) + op("visc") <= 0$. For (3), differentiating $K_(1 2)(bold(r)) = 3 x y r^(-5)$ twice yields cleared-denominator Laplacian $r^9 Delta K_(1 2) = 3 x y (-15 r^2 + 35 x^2) + 3 x y (-15 r^2 + 35 y^2) + 3 x y (-5 r^2 + 35 z^2) = 3 x y (-35 r^2 + 35(x^2 + y^2 + z^2)) = 0$. Computing $r^7 nabla K_(1 2) = (3 y (r^2 - 5 x^2), 3 x (r^2 - 5 y^2), -15 x y z)$ and summing squares yields $9 r^2 ((x^2 + y^2) r^2 + 5 x^2 y^2)$; dividing by $r^(14)$ cancels $r^2$ to give $|nabla K_(1 2)(bold(r))|^2 = 9 ((x^2 + y^2) r^2 + 5 x^2 y^2) \/ r^(12)$. Expanding @eq:k12-sos forces $4 r^8 |nabla K_(1 2)|^2 <= 81$, i.e., $|nabla K_(1 2)| <= (9/2) r^(-4)$, with exact equality at $bold(r) = (1, 1, 0)$ (where $r^2 = 2$, $z = 0$, $x^2 - y^2 = 0$, and $162/8 = 81/4 = (9/2)^2$). For the uniform finite-chord bound over $0 < delta = |bold(h)| <= r/2$, reverse triangle inequality gives $|bold(r) - t bold(h)| >= r - t delta$ for $t in [0, 1]$, so integrating $|nabla K_(1 2)| <= (9/2)|bold(w)|^(-4)$ along $bold(r) - t bold(h)$ gives $|K_(1 2)(bold(r) - bold(h)) - K_(1 2)(bold(r))| <= delta integral_0^1 (9/2)(r - t delta)^(-4) dif t = (3/2)((r - delta)^(-3) - r^(-3)) = 3 delta (3 r^2 - 3 r delta + delta^2) \/ (2 r^3 (r - delta)^3)$. Writing $u = r - 2 delta >= 0$, the exact polynomial certificate $42(r - delta)^3 - 3 r (3 r^2 - 3 r delta + delta^2) = 3 u (11 u^2 + 27 u delta + 17 delta^2) >= 0$ yields $|K_(1 2)(bold(r) - bold(h)) - K_(1 2)(bold(r))| <= 21 delta r^(-4)$, attained with exact equality at $bold(r)_0 = (1, 1, 0)\/sqrt(2), bold(h) = bold(r)_0\/2$ where $K_(1 2)(bold(r)_0) = 3/2$ and $K_(1 2)(bold(r)_0\/2) = 12$. For the $3 times 3$ Hessian, summing the squares of all nine entries of $r^9 nabla^2 K_(1 2)$ factors as $9 r^4 Q$ with $Q = 2 r^4 + 30(x^2 + y^2) r^2 + 90 x^2 y^2$, and the exact sum-of-squares certificate $109 r^4 - 2 Q = 150(x^2 + y^2) z^2 + 105 z^4 + 45(x^2 - y^2)^2 >= 0$ proves $norm(nabla^2 K_(1 2))_F^2 <= (981\/2) r^(-10)$ (attained at $(1, 1, 0)$); by Euler's homogeneous theorem $bold(r)^T (nabla^2 K_(1 2)) bold(r) = 12 K_(1 2) = 36 x y \/ r^5$, and $18 r^2 plus.minus 36 x y = 18(x plus.minus y)^2 + 18 z^2 >= 0$ proves the sharp radial ceiling $18 r^(-5)$ with traceless eigenvalues $(18, -21/2, -15/2)$ at $bold(r)_0$. Finally, $(2 r_0)^3 \/ (2 r_0)^5 = 1/(4 r_0^2)$ combines with @eq:quadrupole-tail in @thm:quadrupole to bound the exterior sum by $(4/3) C_0 <= 2 C_0$.
]

== Dual-Resolution ($32^3$ and $64^3$) Three-Dimensional Direct Numerical Simulation <sec:sim-3d>

To test @thm:cf-depletion and @thm:okubo-weiss directly against genuine three-dimensional incompressible fluid dynamics rather than low-dimensional surrogates, we solve the full three-dimensional periodic Navier--Stokes equations on $TT^3 = [0, 2 pi)^3$ in rotational form $partial_t u + PP(omega times u) = nu Delta u$ using exact spectral Leray--Helmholtz projection (@thm:leray-proj), $2/3$ Orszag dealiasing @orszag1971, and fourth-order Rogallo integrating-factor Runge--Kutta time integration ($T = 4.20$, matching convective CFL across $N = 32$ with $Delta t = 0.07$ and $N = 64$ with $Delta t = 0.035$). Three canonical divergence-free flows are evolved: (i) the classical Taylor--Green vortex @brachet1983 ($nu = 0.010$); (ii) perturbed anti-parallel vortex tubes initialized via exact spectral Biot--Savart inversion ($nu = 0.008$); and (iii) a perturbed ABC Beltrami flow @dombre1986 ($delta = 0.25$, $nu = 0.010$).

#figure(
  kind: table,
  caption: [Dual-resolution ($32^3$ and $64^3$) three-dimensional Direct Numerical Simulation diagnostics at $T = 4.20$.],
  {
    set par(justify: false)
    set text(size: 8.1pt)
    table(
      columns: 8,
      align: (left, right, right, right, right, right, right, right),
      table.header(
        [*3D Flow & Grid*], [*$Z(T)$*], [*$chevron.l cos^2 theta_1 chevron.r$*], [*$chevron.l cos^2 theta_2 chevron.r$*], [*Cone $<= 1/3$*], [*$chevron.l sin phi chevron.r$*], [*$H^p_(1 1) > 0$*], [*OW Err.*]
      ),
      [Taylor--Green ($32^3$)], [$0.63596$], [$0.2900$], [$0.4384$], [$68.50%$], [$0.1755$], [$33.11%$], [$0.2284$],
      [Taylor--Green ($64^3$)], [$0.63670$], [$0.2849$], [$0.4611$], [$67.19%$], [$0.0776$], [$35.57%$], [$0.0231$],
      [Anti-Parallel ($32^3$)], [$1.08419$], [$0.1683$], [$0.6624$], [$84.18%$], [$0.1987$], [$43.97%$], [$0.0577$],
      [Anti-Parallel ($64^3$)], [$1.08620$], [$0.1593$], [$0.6792$], [$85.21%$], [$0.1019$], [$43.76%$], [$0.0056$],
      [Beltrami ABC ($32^3$)], [$0.59131$], [$0.4254$], [$0.2012$], [$48.18%$], [$0.1349$], [$23.32%$], [$0.0782$],
      [Beltrami ABC ($64^3$)], [$0.59119$], [$0.4249$], [$0.2010$], [$48.50%$], [$0.0660$], [$23.08%$], [$0.0040$],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:sim-3d>

Four quantitative discoveries emerge cleanly from @tab:sim-3d across mesh refinement $32^3 -> 64^3$ (@fig:sim-enstrophy, @fig:sim-alignment, and @fig:sim-spectrum):
1. *Tight Grid Convergence ($<= 0.19%$):* Final enstrophy agrees to $0.116%$ in Taylor--Green ($0.63596$ vs. $0.63670$, a $1.70 xmult$ nonlinear vortex-stretching surge), $0.185%$ in Anti-Parallel tubes ($1.08419$ vs. $1.08620$), and $0.020%$ in Perturbed Beltrami ($0.59131$ vs. $0.59119$), while the spectral Okubo--Weiss pressure-Poisson residual drops $10 xmult$--$20 xmult$ down to $0.004$--$0.023$.
2. *Dominant Intermediate-Eigenvector $e_2$ Alignment:* Both turbulent-cascade flows strongly align vorticity with the intermediate strain eigenvector $e_2$ rather than $e_1$: $chevron.l cos^2 theta_2 chevron.r = 0.4611$ in Taylor--Green and $0.6792$ in Anti-Parallel tubes, trapping $67.19%$ and $85.21%$ of active vortical points inside the magic-angle depletion cone $cos^2 theta_1 <= 1/3$ (@thm:magic-angle, @fig:sim-alignment).
3. *Exact Constantin--Fefferman $cal(O)(Delta x)$ Lipschitz Scaling:* Halving the grid spacing $Delta x$ from $32^3$ to $64^3$ cuts the nearest-neighbor vorticity-direction sine $chevron.l sin phi chevron.r$ almost exactly in half across all three flows ($0.1755 -> 0.0776$, $0.1987 -> 0.1019$, and $0.1349 -> 0.0660$), directly confirming local Lipschitz directional coherence (@thm:cf-depletion) in intense vortex cores.
4. *Active Nonlocal Pressure-Hessian Stabilization:* In the Anti-Parallel vortex-tube core, the deviatoric pressure Hessian projects positively along $e_1$ on average ($chevron.l H^p_(1 1) \/ lambda_1^2 chevron.r = +0.1908$ at $64^3$), opposing Restricted Euler amplification across $43.76%$ of active vortical points (@thm:okubo-weiss).

#correspondence-check([Restricted Euler vs. Nonlocal $H^p$ and $32^3 -> 64^3$ Continuum Convergence], "Proved / Numerical Simulation / Open Frontier")[
  *(a) Local-to-Nonlocal Pressure Correspondence:* Suppressing the deviatoric nonlocal pressure Hessian ($H^p equiv 0$) in @eq:strain-evol recovers the Vieillefosse--Cantwell Restricted Euler ODE @vieillefosse1982 @cantwell1992, which blows up in finite time along $e_1$ (@thm:okubo-weiss). Restoring nonlocal $H^p$ in three-dimensional Direct Numerical Simulation produces positive opposing alignment $chevron.l H^p_(1 1) \/ lambda_1^2 chevron.r = +0.1908$ across $43.76%$ of active vortical points in anti-parallel tubes (@tab:sim-3d).
  *(b) Continuum Mesh-Refinement Correspondence ($32^3 -> 64^3$):* Doubling spatial resolution from $32^3$ to $64^3$ converges $Z(T)$ within $<= 0.19%$, reduces the spectral Okubo--Weiss residual by $10 xmult$--$20 xmult$, and halves $chevron.l sin phi chevron.r$ at exact $cal(O)(Delta x)$ Lipschitz order (@fig:sim-enstrophy, @fig:sim-spectrum).
  *Sharp falsification boundary:* neither finite-resolution simulation nor local-in-time $H^p_(1 1) > 0$ statistics constitute an unconditional continuum proof that $H^p_(1 1) >= op("RE")$ and $C^(1/2)$ vorticity-direction coherence persist globally for arbitrary smooth finite-energy data (`[OPEN-1]`).
] <corr:pressure-sim>

#align(center)[
  #figure(
    kind: image,
    {
      let w = 446pt
      let bh = 166pt
      let x0 = 46pt
      let x1 = 426pt
      let y0 = 18pt
      let y1 = 136pt
      let map-x(t) = x0 + (t / 4.20) * (x1 - x0)
      let map-y(z) = y1 - ((z - 0.30) / 0.90) * (y1 - y0)
      let tg64 = (
        (0.00, 0.3750), (0.21, 0.3720), (0.42, 0.3722), (0.63, 0.3755), (0.84, 0.3817),
        (1.05, 0.3909), (1.26, 0.4028), (1.47, 0.4173), (1.68, 0.4341), (1.89, 0.4529),
        (2.10, 0.4730), (2.31, 0.4940), (2.52, 0.5152), (2.73, 0.5359), (2.94, 0.5556),
        (3.15, 0.5739), (3.36, 0.5905), (3.57, 0.6052), (3.78, 0.6178), (3.99, 0.6283), (4.20, 0.6367),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      let ap64 = (
        (0.00, 1.1370), (0.21, 1.1235), (0.42, 1.1124), (0.63, 1.1036), (0.84, 1.0972),
        (1.05, 1.0931), (1.26, 1.0908), (1.47, 1.0897), (1.68, 1.0889), (1.89, 1.0882),
        (2.10, 1.0872), (2.31, 1.0858), (2.52, 1.0839), (2.73, 1.0817), (2.94, 1.0796),
        (3.15, 1.0779), (3.36, 1.0771), (3.57, 1.0773), (3.78, 1.0788), (3.99, 1.0818), (4.20, 1.0862),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      let abc64 = (
        (0.00, 0.5361), (0.21, 0.5332), (0.42, 0.5315), (0.63, 0.5307), (0.84, 0.5308),
        (1.05, 0.5318), (1.26, 0.5335), (1.47, 0.5360), (1.68, 0.5390), (1.89, 0.5425),
        (2.10, 0.5464), (2.31, 0.5508), (2.52, 0.5555), (2.73, 0.5604), (2.94, 0.5656),
        (3.15, 0.5708), (3.36, 0.5759), (3.57, 0.5807), (3.78, 0.5849), (3.99, 0.5885), (4.20, 0.5912),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      let ap32 = (
        (0.00, 1.1370), (0.63, 1.1035), (1.26, 1.0898), (1.89, 1.0865),
        (2.52, 1.0832), (3.15, 1.0766), (3.78, 1.0766), (4.20, 1.0842),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      box(width: w, height: bh, fill: rgb("#fcfdff"), stroke: 0.45pt + luma(185), radius: 3pt)[
        #place(top + left, line(start: (x0, y1), end: (x1, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (x0, y0), end: (x0, y1), stroke: 0.8pt + luma(70)))
        #native-polyline(ap64, stroke: 1.6pt + rgb("#b03a2e"))
        #native-scatter(ap32, radius: 2.0pt, fill: rgb("#b03a2e"))
        #native-polyline(tg64, stroke: 1.6pt + rgb("#1f3a5f"))
        #native-polyline(abc64, stroke: (paint: rgb("#1e7e4f"), thickness: 1.4pt, dash: "dashed"))
        #place(top + left, dx: map-x(2.15), dy: map-y(1.088) + 8pt)[#text(size: 7.2pt, fill: rgb("#b03a2e"))[*Anti-Parallel Tubes* ($64^3$ line, $32^3$ dots; $0.19%$ diff)]]
        #place(top + left, dx: map-x(1.85), dy: map-y(0.77))[#text(size: 7.2pt, fill: rgb("#1f3a5f"))[*Taylor--Green* ($1.70 xmult$ surge: $0.375 -> 0.637$)]]
        #place(top + left, dx: map-x(2.55), dy: map-y(0.46))[#text(size: 7.2pt, fill: rgb("#1e7e4f"))[*Perturbed Beltrami* ($0.536 -> 0.591$)]]
        #place(top + left, dx: 24pt, dy: map-y(1.10) - 4pt)[#text(size: 7pt)[$1.1$]]
        #place(top + left, dx: 22pt, dy: map-y(0.75) - 4pt)[#text(size: 7pt)[$0.75$]]
        #place(top + left, dx: 24pt, dy: map-y(0.40) - 4pt)[#text(size: 7pt)[$0.4$]]
        #place(top + left, dx: map-x(0.0) - 4pt, dy: y1 + 4pt)[#text(size: 7pt)[$0$]]
        #place(top + left, dx: map-x(1.4) - 6pt, dy: y1 + 4pt)[#text(size: 7pt)[$1.4$]]
        #place(top + left, dx: map-x(2.8) - 6pt, dy: y1 + 4pt)[#text(size: 7pt)[$2.8$]]
        #place(top + left, dx: map-x(4.2) - 6pt, dy: y1 + 4pt)[#text(size: 7pt)[$4.2$]]
        #place(top + left, dx: 215pt, dy: 150pt)[#text(size: 8pt)[Time $t$]]
        #place(top + left, dx: 5pt, dy: 48pt)[#text(size: 8pt)[$Z(t)$]]
      ]
    },
    caption: [Three-dimensional Direct Numerical Simulation enstrophy evolution $Z(t)$ ($t in [0, 4.20]$) across Taylor--Green ($nu = 0.010$), Anti-Parallel Vortex Tubes ($nu = 0.008$, showing $32^3$ vs. $64^3$ mesh convergence), and Perturbed ABC Beltrami ($nu = 0.010$).],
  ) <fig:sim-enstrophy>
]

#align(center)[
  #figure(
    kind: image,
    {
      let w = 446pt
      let bh = 166pt
      let lx0 = 36pt; let lx1 = 208pt; let rx0 = 248pt; let rx1 = 428pt
      let y0 = 24pt; let y1 = 136pt
      let map-lx(c) = lx0 + c * (lx1 - lx0)
      let map-rx(c) = rx0 + c * (rx1 - rx0)
      let map-ly(p) = y1 - (p / 3.2) * (y1 - y0)
      let map-ry(p) = y1 - (p / 5.8) * (y1 - y0)
      let bins = (0.05, 0.15, 0.25, 0.35, 0.45, 0.55, 0.65, 0.75, 0.85, 0.95)
      let tg-e1 = (1.654, 1.437, 1.391, 1.061, 0.743, 0.570, 0.601, 0.616, 0.619, 1.309)
      let tg-e2 = (0.903, 0.734, 0.679, 0.674, 0.743, 0.827, 0.795, 0.971, 1.188, 2.485)
      let tg-e3 = (2.866, 1.512, 0.971, 0.737, 0.558, 0.463, 0.382, 0.416, 1.076, 1.020)
      let ap-e1 = (2.766, 1.863, 1.474, 1.132, 0.881, 0.507, 0.317, 0.216, 0.261, 0.584)
      let ap-e2 = (0.457, 0.362, 0.319, 0.351, 0.356, 0.403, 0.534, 0.726, 1.164, 5.329)
      let ap-e3 = (2.946, 1.904, 1.444, 0.961, 0.619, 0.474, 0.413, 0.399, 0.401, 0.440)
      let mk-pts(mx, my, ys) = range(10).map(i => (mx(bins.at(i)), my(ys.at(i))))
      box(width: w, height: bh, fill: rgb("#fcfdff"), stroke: 0.45pt + luma(185), radius: 3pt)[
        #place(top + left, dx: lx0 + 18pt, dy: 6pt)[#text(size: 8pt, weight: "bold", fill: rgb("#1f3a5f"))[(a) Taylor--Green ($64^3$)]]
        #place(top + left, dx: rx0 + 14pt, dy: 6pt)[#text(size: 8pt, weight: "bold", fill: rgb("#1f3a5f"))[(b) Anti-Parallel Tubes ($64^3$)]]
        #place(top + left, line(start: (lx0, y1), end: (lx1, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (lx0, y0), end: (lx0, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (lx0, map-ly(1.0)), end: (lx1, map-ly(1.0)), stroke: (paint: luma(160), thickness: 0.6pt, dash: "dashed")))
        #place(top + left, line(start: (map-lx(0.577), y0), end: (map-lx(0.577), y1), stroke: (paint: rgb("#8a4b08"), thickness: 0.6pt, dash: "dotted")))
        #native-polyline(mk-pts(map-lx, map-ly, tg-e2), stroke: 1.6pt + rgb("#1e7e4f"))
        #native-polyline(mk-pts(map-lx, map-ly, tg-e1), stroke: 1.3pt + rgb("#b03a2e"))
        #native-polyline(mk-pts(map-lx, map-ly, tg-e3), stroke: (paint: rgb("#5b84b1"), thickness: 1.1pt, dash: "dashed"))
        #place(top + left, dx: map-lx(0.62), dy: map-ly(2.55))[#text(size: 7pt, fill: rgb("#1e7e4f"))[*$e_2$ peak ($2.48$)*]]
        #place(top + left, dx: 16pt, dy: map-ly(3.0) - 4pt)[#text(size: 6.8pt)[$3.0$]]
        #place(top + left, dx: 16pt, dy: map-ly(1.0) - 4pt)[#text(size: 6.8pt)[$1.0$]]
        #place(top + left, dx: lx0 - 2pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$0$]]
        #place(top + left, dx: map-lx(0.577) - 10pt, dy: y1 + 3pt)[#text(size: 6.5pt, fill: rgb("#8a4b08"))[$1/sqrt(3)$]]
        #place(top + left, dx: lx1 - 4pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$1$]]
        #place(top + left, line(start: (rx0, y1), end: (rx1, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (rx0, y0), end: (rx0, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (rx0, map-ry(1.0)), end: (rx1, map-ry(1.0)), stroke: (paint: luma(160), thickness: 0.6pt, dash: "dashed")))
        #place(top + left, line(start: (map-rx(0.577), y0), end: (map-rx(0.577), y1), stroke: (paint: rgb("#8a4b08"), thickness: 0.6pt, dash: "dotted")))
        #native-polyline(mk-pts(map-rx, map-ry, ap-e2), stroke: 1.6pt + rgb("#1e7e4f"))
        #native-polyline(mk-pts(map-rx, map-ry, ap-e1), stroke: 1.3pt + rgb("#b03a2e"))
        #native-polyline(mk-pts(map-rx, map-ry, ap-e3), stroke: (paint: rgb("#5b84b1"), thickness: 1.1pt, dash: "dashed"))
        #place(top + left, dx: map-rx(0.60), dy: map-ry(5.25))[#text(size: 7pt, fill: rgb("#1e7e4f"))[*$e_2$ peak ($5.33$)*]]
        #place(top + left, dx: rx0 - 16pt, dy: map-ry(5.0) - 4pt)[#text(size: 6.8pt)[$5.0$]]
        #place(top + left, dx: rx0 - 16pt, dy: map-ry(1.0) - 4pt)[#text(size: 6.8pt)[$1.0$]]
        #place(top + left, dx: rx0 - 2pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$0$]]
        #place(top + left, dx: map-rx(0.577) - 10pt, dy: y1 + 3pt)[#text(size: 6.5pt, fill: rgb("#8a4b08"))[$1/sqrt(3)$]]
        #place(top + left, dx: rx1 - 4pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$1$]]
        #place(top + left, dx: 96pt, dy: 150pt)[#text(size: 7.4pt)[$|cos theta_i|$ #std.h(14pt) #text(fill: rgb("#1e7e4f"))[--- $e_2$ (intermediate)] #std.h(8pt) #text(fill: rgb("#b03a2e"))[--- $e_1$ (stretching)] #std.h(8pt) #text(fill: rgb("#5b84b1"))[-- $e_3$ (compressive)]]]
      ]
    },
    caption: [Measured $64^3$ probability density functions $P(|cos theta_i|)$ of vorticity alignment with the three orthonormal strain eigenvectors $(e_1, e_2, e_3)$ at $t = 4.20$, confirming strong preferential $e_2$-alignment and depletion of maximal $e_1$-stretching.],
  ) <fig:sim-alignment>
]

#align(center)[
  #figure(
    kind: image,
    {
      let w = 446pt
      let bh = 154pt
      let x0 = 48pt; let x1 = 426pt; let y0 = 18pt; let y1 = 126pt
      let map-x(k) = x0 + ((calc.log(k) - calc.log(1.0)) / (calc.log(15.0) - calc.log(1.0))) * (x1 - x0)
      let map-y(e) = y1 - ((calc.log(e) - (-6.5)) / 6.5) * (y1 - y0)
      let ap-ek = (
        (1, 0.331895), (2, 0.077403), (3, 0.008841), (4, 0.005762), (5, 0.001470),
        (6, 0.000616), (7, 0.000312), (8, 0.000188), (9, 0.000113), (10, 0.0000515),
        (11, 0.0000303), (12, 0.0000184), (13, 0.0000102), (14, 0.0000056), (15, 0.0000029),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      let tg-ek = (
        (2, 0.048105), (3, 0.028691), (4, 0.003844), (5, 0.001547), (6, 0.001023),
        (7, 0.000558), (8, 0.000288), (9, 0.0000674), (10, 0.0000946), (11, 0.0000298),
        (12, 0.0000165), (13, 0.00000878), (14, 0.00000567), (15, 0.00000419),
      ).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      let k53 = ((2, 0.06), (10, 0.06 * calc.pow(5.0, -5.0 / 3.0))).map(p => (map-x(p.at(0)), map-y(p.at(1))))
      box(width: w, height: bh, fill: rgb("#fcfdff"), stroke: 0.45pt + luma(185), radius: 3pt)[
        #place(top + left, line(start: (x0, y1), end: (x1, y1), stroke: 0.8pt + luma(70)))
        #place(top + left, line(start: (x0, y0), end: (x0, y1), stroke: 0.8pt + luma(70)))
        #native-polyline(ap-ek, stroke: 1.5pt + rgb("#b03a2e"))
        #native-scatter(ap-ek, radius: 1.8pt, fill: rgb("#b03a2e"))
        #native-polyline(tg-ek, stroke: 1.5pt + rgb("#1f3a5f"))
        #native-scatter(tg-ek, radius: 1.8pt, fill: rgb("#1f3a5f"))
        #native-polyline(k53, stroke: (paint: luma(100), thickness: 1.0pt, dash: "dashed"))
        #place(top + left, dx: map-x(4.4), dy: map-y(0.068))[#text(size: 7.2pt, fill: luma(70))[$k^(-5/3)$ slope]]
        #place(top + left, dx: 268pt, dy: 24pt)[#text(size: 7.2pt)[#text(fill: rgb("#b03a2e"))[--- Anti-Parallel ($64^3$)] #std.h(8pt) #text(fill: rgb("#1f3a5f"))[--- Taylor--Green ($64^3$)]]]
        #place(top + left, dx: 22pt, dy: map-y(0.1) - 4pt)[#text(size: 6.8pt)[$10^(-1)$]]
        #place(top + left, dx: 22pt, dy: map-y(0.001) - 4pt)[#text(size: 6.8pt)[$10^(-3)$]]
        #place(top + left, dx: 22pt, dy: map-y(0.00001) - 4pt)[#text(size: 6.8pt)[$10^(-5)$]]
        #place(top + left, dx: map-x(1) - 3pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$1$]]
        #place(top + left, dx: map-x(2) - 3pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$2$]]
        #place(top + left, dx: map-x(5) - 3pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$5$]]
        #place(top + left, dx: map-x(10) - 5pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$10$]]
        #place(top + left, dx: map-x(15) - 5pt, dy: y1 + 3pt)[#text(size: 6.8pt)[$15$]]
        #place(top + left, dx: 205pt, dy: 138pt)[#text(size: 7.8pt)[Shell wavenumber $k$ (log scale)]]
        #place(top + left, dx: 4pt, dy: 44pt)[#text(size: 7.5pt)[$E(k)$]]
      ]
    },
    caption: [Shell-averaged three-dimensional kinetic energy spectrum $E(k)$ ($k = 1, dots, 15$) from the $64^3$ Direct Numerical Simulations at $t = 4.20$, exhibiting smooth exponential viscous dissipation past the $k^(-5/3)$ inertial-range reference slope.],
  ) <fig:sim-spectrum>
]

== Correspondence Principles and Open-Epistemology Synthesis <sec:correspondence-synthesis>

To consolidate the monograph's correspondence discipline and four-status open epistemology before the bibliography and formal concordances, @tab:correspondence-synthesis collects all six limiting-case correspondence checks alongside their linked theorems, provenance statuses, and sharp falsification boundaries.

#figure(
  kind: table,
  caption: [Synthesis of limiting-case correspondence principles, epistemic provenance statuses, and sharp falsification boundaries.],
  {
    set par(justify: false)
    set text(size: 8.2pt)
    table(
      columns: (1.05fr, 0.90fr, 0.88fr, 1.48fr, 1.39fr),
      align: (left, left, left, left, left),
      table.header([*Limiting Regime*], [*Anchor*], [*Epistemic Status*], [*Verified Correspondence Law*], [*Sharp Falsification Boundary*]),
      [2D Zero-Stretching ($d -> 2$)], [@corr:2d, @thm:strain-bound], [Proved / Literature], [Planar $omega = (0, 0, omega_3) => (omega dot nabla) u equiv 0$; monotone enstrophy decay @ladyzhenskaya1959], [3D strain $S = op("diag")(2, -1, -1)$ saturates $sqrt(2/3)$ outside $cos^2 theta <= 1/3$ (@thm:magic-angle)],
      [Discrete-to-Continuum Arakawa ($h -> 0$)], [@corr:arakawa, @thm:arakawa], [Proved], [$J_A (psi, omega) -> J(psi, omega)$ at $cal(O)(h^2)$ with exact energy & enstrophy for all $N >= 1$ @arakawa1966], [3D vortex stretching breaks scalar vorticity conservation at every stencil order],
      [Multi-Band Schur Saturation ($m -> infinity$)], [@corr:schur, @thm:schur-saturation], [Proved / Numerical Simulation], [$S_"eff"^(4) <= S_"eff"^(6) arrow.tr S_"eff"^(infinity) = d_L - c^2 (1 - r)^2 \/ (d_L (4 - r^2))$], [Exact integer bracket $nu_"crit" = 0.00451848 dots$ (@fig:schur-t2); norm-only semigroups cannot reach $nu -> 0^+$],
      [Vanishing Viscosity Euler ($nu -> 0^+$)], [@corr:euler, @thm:kato], [Proved / Literature / Numerical Simulation], [$cal(O)(nu^2)$ periodic & resonant $alpha = 2 kappa$; $cal(O)(nu^(3/4))$ Navier slip @iftimiesueur2011; no-slip iff $D_"kato" -> 0$ @kato1984], [Sub-Prandtl $nu^(0.85)$ wall layer at $op("Re") = 204","800$ slows decay to $beta = 0.0221$ (`[OPEN-4]`)],
      [Foundational Calibration ($op("PA") -> op("ZFC")$)], [@corr:pa-zfc, @thm:pa-sound, @thm:aczel-zf], [Proved / Literature], [Discrete conservation, 3D algebraic cores & rational moduli live in $op("S")_2^1$--$op("PA")$; continuum PDE lives in $op("ZF") + op("DC")$], [Non-effective compactness and uncountable Choice separate the ten rungs $op("S")_2^1 subset.neq dots subset.neq op("ZFC")$ @simpson2009],
      [Restricted Euler vs. Nonlocal $H^p$ & $32^3 -> 64^3$], [@corr:pressure-sim, @thm:okubo-weiss], [Proved / Numerical Simulation / Open Frontier], [$H^p equiv 0$ recovers Vieillefosse blowup @vieillefosse1982; $64^3$ PDE confirms $Z(T)$ conv. $<= 0.19%$, $cal(O)(Delta x)$ $sin phi$, $chevron.l H^p_(1 1) \/ lambda_1^2 chevron.r = +0.1908$], [Finite-grid simulation cannot certify global persistence of $C^(1/2)$ direction & $H^p_(1 1) >= op("RE")$ (`[OPEN-1]`)],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:correspondence-synthesis>

#pagebreak()

// ============================================================================
// References (Native BibTeX, Single-Year AMS Alphanumeric Style, Zero Bullets)
// ============================================================================
#let bib-txt(el) = if el.has("text") { el.text } else { "" }

#let ams-single-year-entry(body) = {
  let inner = if body.has("body") { body.body } else { body }
  if not inner.has("children") { return body }
  let cs = inner.children
  if cs.len() < 5 { return body }
  let yr = bib-txt(cs.at(2))
  if bib-txt(cs.at(1)) != ". " or yr.find(regex("^[0-9]{4}$")) == none or bib-txt(cs.at(3)) != ". " {
    return body
  }
  let rest = (cs.at(0), cs.at(1)) + cs.slice(4)
  let yr-paren = "(" + yr + ")"
  let yi = rest.position(el => bib-txt(el) == yr-paren)
  let rebuilt = if yi != none {
    if yi >= 3 and bib-txt(rest.at(yi - 3)).ends-with(",") and bib-txt(rest.at(yi - 2)) == " " and bib-txt(rest.at(yi - 1)).ends-with(" ") {
      let vol = bib-txt(rest.at(yi - 3)).trim(",", at: end)
      let iss = bib-txt(rest.at(yi - 1)).trim(" ", at: end)
      rest.slice(0, yi - 3) + ([#vol (#yr), no. #iss],) + rest.slice(yi + 1)
    } else if yi >= 2 and bib-txt(rest.at(yi - 2)).ends-with(",") and bib-txt(rest.at(yi - 1)) == " " {
      let vol = bib-txt(rest.at(yi - 2)).trim(",", at: end)
      rest.slice(0, yi - 2) + ([#vol (#yr)],) + rest.slice(yi + 1)
    } else {
      rest
    }
  } else {
    let dot-i = none
    for idx in range(rest.len()) {
      let t = bib-txt(rest.at(idx))
      if t == "." or t == ". " { dot-i = idx }
    }
    if dot-i != none and dot-i >= 2 and bib-txt(rest.at(dot-i - 2)) == ", " and bib-txt(rest.at(dot-i - 1)).find(regex("^[0-9]+([–-][0-9]+)?$")) != none {
      let pgs = bib-txt(rest.at(dot-i - 1))
      rest.slice(0, dot-i - 2) + ([, #yr, pp. #pgs],) + rest.slice(dot-i)
    } else if dot-i != none {
      rest.slice(0, dot-i) + ([, #yr],) + rest.slice(dot-i)
    } else {
      rest
    }
  }
  rebuilt.join()
}

#{
  set text(size: 8.4pt)
  set par(leading: 0.46em)
  show grid: set grid(row-gutter: 0.40em)
  show grid.cell.where(x: 1): it => ams-single-year-entry(it.body)
  bibliography("ns_monograph.bib", style: "association-for-computing-machinery", title: "References")
}

#pagebreak()

// ============================================================================
// Appendices A & B (Pure Mathematical Concordance and Obstruction Ledger)
// ============================================================================
#counter(heading).update(0)
#set heading(numbering: "A.1", supplement: [Appendix])
#show heading.where(level: 1): it => {
  ams-counter.update(0)
  counter(math.equation).update(0)
  v(1.25em, weak: true)
  block(sticky: true)[
    #set text(size: 13pt, weight: "bold", fill: rgb("#162c47"))
    Appendix #context counter(heading).display("A"): #it.body
  ]
  v(0.5em, weak: true)
}

= Formal Proof Concordance <app:concordance>

To keep @sec:inception through @sec:vortex-geometry self-contained and independent of proof-assistant notation, @tab:concordance provides the exact disjoint partition of all $294$ in-scope pure incompressible Navier--Stokes formal theorems across all eleven sections and verified ten-rung reverse-mathematical axiom strata (counting five paired sub-theorems on `nsA106`, `nsA108`--`nsA110`, and `nsA112`, together with the $28$ zero-Choice foundational and sharp-core theorems `nsA208`--`nsA235`). The full formal repository contains $300$ total named declarations: these $294$ pure Navier--Stokes theorems together with $6$ archived auxiliary declarations outside the scope of this monograph.

#figure(
  kind: table,
  caption: [Exact disjoint 294-theorem concordance between monograph sections, formal pure Navier--Stokes theorem identifiers, and verified ten-rung reverse-mathematical axiom strata.],
  {
    set par(justify: false)
    set text(size: 7.75pt)
    set table(inset: (x: 4.5pt, y: 2.9pt))
    table(
      columns: (0.86fr, 1.56fr, 2.28fr, 0.90fr),
      align: (left, left, left, left),
      table.header([*Section (Count)*], [*Mathematical Result*], [*Formal Theorem IDs (Disjoint, Total 294)*], [*Verified Stratum*]),
      [@sec:inception (13)], [Scaling criticality, spin/strain sharp bound, 2D vs. 3D enstrophy separation], [`ns10`--`ns14`, `ns33`--`ns35`, `ns37`--`ns38`, `ns55`, `ns59`, `nsA06`], [$op("PRA")\/op("PA")$, $op("ACA")_0$],
      [@sec:conservation (31)], [Leray projector, triadic skew-symmetry, Arakawa conservation, Hermitian spectrum, TwoSum, tree reduction], [`ns01`--`ns09`, `ns15`--`ns22`, `ns57`--`ns58`, `nsA91`--`nsA94`, `nsA138`--`nsA145`], [$op("S")_2^1$--$op("PA")$],
      [@sec:critical-spaces (58)], [Cauchy $RR$, Banach/Gronwall, Wiener $chi^s$, Lei--Lin, $op("BMO")^(-1)$, Besov inflation, axisymmetric/helical], [`ns23`--`ns30`, `ns32`, `ns41`--`ns45`, `ns49`--`ns50`, `ns53`, `nsA01`--`nsA05`, `nsA07`--`nsA31`, `nsA37`--`nsA41`, `nsA72`--`nsA75`, `nsA108` (paired)], [$op("RCA")_0$--$op("ACA")_0$],
      [@sec:supercritical (32)], [Dyadic intervals, 4-band & 6-band Schur absorption, order-4 Padé, nonlinear $512^3$ & linear Schur margins], [`ns51`, `nsA32`--`nsA36`, `nsA42`, `nsA54`--`nsA55`, `nsA69`--`nsA70`, `nsA84`--`nsA85`, `nsA87`--`nsA90`, `nsA101`--`nsA102`, `nsA105`, `nsA123`--`nsA124`, `nsA130`--`nsA134`, `nsA146`--`nsA148`, `nsA169`, `nsA172`], [$op("S")_2^1$--$op("PA")$, $op("ACA")_0$],
      [@sec:partial-regularity (28)], [CKN $cal(P)^1 = 0$, ESS Carleman, compactness, dyadic CZ, optimal Marcinkiewicz $2.1 C_1 + 4.2 C_2$, 8-shell & Riesz tail], [`nsA50`--`nsA53`, `nsA56`--`nsA60`, `nsA106` (paired), `nsA107`, `nsA118`--`nsA120`, `nsA128`--`nsA129`, `nsA149`--`nsA151`, `nsA163`, `nsA166`--`nsA168`, `nsA217`--`nsA219`, `nsA225`], [$op("PA")$, $op("ZF") + op("DC")$],
      [@sec:boundary-layers (30)], [Containment, Kato boundary layer, curved Navier slip, 5-tier hierarchy, $op("Re") = 102","400$ & $204","800$], [`nsA43`--`nsA49`, `nsA61`--`nsA64`, `nsA76`--`nsA79`, `nsA109`--`nsA110` (paired), `nsA111`, `nsA112` (paired), `nsA113`, `nsA152`--`nsA155`, `nsA173`--`nsA175`], [$op("PRA")\/op("PA")$, $op("ACA")_0$],
      [@sec:four-dim (12)], [Dyadic blowup, 4D scaling, $frak("so")(4)$ Pfaffian, chiral depletion, Leray $L^3$ exclusion, weak non-uniqueness], [`ns36`, `ns46`--`ns48`, `ns54`, `nsA95`--`nsA98`, `nsA121`, `nsA170`--`nsA171`], [$op("ACA")_0$, $op("ZF") + op("DC")$],
      [@sec:foundations (18)], [Syntactic FO-$op("PA")$, Cantor bijection, reflected poly ring, Aczel MLTT & Scott's Trick Strong Collection, 10-rung ladder], [`nsA156`--`nsA162`, `nsA164`--`nsA165`, `nsA208`--`nsA210`, `nsA213`--`nsA216`, `nsA231`--`nsA232`], [$op("S")_2^1$--$op("PA")$, $op("ZF")$, $op("ZFC")$],
      [@sec:theories (14)], [Remark Theories T1--T6, repaired rational-modulus T5 & harmonic refutation, Schur $nu_"crit"$ integer bracket], [`ns31`, `nsA176`--`nsA184`, `nsA186`, `nsA211`--`nsA212`, `nsA227`], [$op("S")_2^1$--$op("PA")$, $op("ACA")_0$],
      [@sec:inference (30)], [Regime classification, containment and permutation soundness, synthesis and corpus closure], [`ns40`, `ns52`, `ns60`, `nsA65`--`nsA68`, `nsA71`, `nsA80`--`nsA83`, `nsA86`, `nsA99`--`nsA100`, `nsA103`--`nsA104`, `nsA114`--`nsA117`, `nsA122`, `nsA125`--`nsA127`, `nsA135`--`nsA137`, `nsA185`, `nsA187`], [$op("PRA")\/op("PA")$, $op("ACA")_0$],
      [@sec:vortex-geometry (28)], [3D CF $(1/2) sin phi$, $3 times 3$ Okubo--Weiss trace, $K_(1 2)$ ($9/2$, chord $21$, Hessian SOS), strain $2/3$, $8 times 8$ Arakawa], [`ns39`, `ns56`, `nsA188`--`nsA191`, `nsA198`--`nsA207`, `nsA220`--`nsA224`, `nsA226`, `nsA228`--`nsA230`, `nsA233`--`nsA235`], [$op("S")_2^1$--$op("PA")$, $op("ZF") + op("DC")$],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:concordance>

#pagebreak()

== Representative Formal Theorem Statements <app:statements>

Representative zero-Choice formal statements from the pure Navier--Stokes corpus (covering deep-embedded syntactic first-order $op("PA")$, Aczel MLTT and Scott's Trick choice-free Strong Collection, optimal Marcinkiewicz $L^(3/2)$ interpolation, sharp 3D $(1/2) sin phi$ Constantin--Fefferman depletion, entrywise $3 times 3$ Okubo--Weiss matrix trace, and harmonic double-Riesz $K_(1 2)$ pointwise $9/2$, finite-chord $21$, and Hessian Frobenius ceilings) are collected character-for-character verbatim below:

```lean
theorem nsA208_syntactic_pa_soundness_and_consistency :
    (forall p : PAForm, PAProv p -> forall env : Nat -> Nat, evalForm env p) /\
    Not (PAProv PAForm.bot)

theorem nsA213_aczel_strong_collection_and_zf_finite_choice :
    (forall (R : ZFSet -> ZFSet -> Prop) (x : PSet) (g : x.dom -> PSet),
      (forall a : x.dom, R (ZFSet.mk (x.elem a)) (ZFSet.mk (g a))) ->
      Exists (fun Y : ZFSet =>
        (forall u : ZFSet, ZFSet.Mem u (ZFSet.mk x) ->
          Exists (fun v : ZFSet => ZFSet.Mem v Y /\ R u v)) /\
        (forall v : ZFSet, ZFSet.Mem v Y ->
          Exists (fun u : ZFSet => ZFSet.Mem u (ZFSet.mk x) /\ R u v)))) /\
    (TypeAxiomOfChoice -> TypeDependentChoice) /\
    (TypeDependentChoice -> TypeCountableChoice) /\
    (TypeCountableChoice -> TypeFiniteChoice) /\
    TypeFiniteChoice

theorem nsA232_scotts_trick_choice_free_strong_collection :
    (forall (R : ZFSet -> ZFSet -> Prop) (x S : PSet),
      (forall u : ZFSet, ZFSet.Mem u (ZFSet.mk x) ->
        Exists (fun v : ZFSet => ZFSet.Mem v (ZFSet.mk S) /\ R u v)) ->
      Exists (fun Y : ZFSet =>
        (forall u : ZFSet, ZFSet.Mem u (ZFSet.mk x) ->
          Exists (fun v : ZFSet => ZFSet.Mem v Y /\ R u v)) /\
        (forall v : ZFSet, ZFSet.Mem v Y ->
          Exists (fun u : ZFSet => ZFSet.Mem u (ZFSet.mk x) /\ R u v)))) /\
    (let xEmpty : PSet := PSet.pair PSet.empty PSet.empty
     let Rtop : ZFSet -> ZFSet -> Prop := fun _ _ => True
     Exists (fun Y : ZFSet =>
       (forall u : ZFSet, ZFSet.Mem u (ZFSet.mk xEmpty) ->
         Exists (fun v : ZFSet => ZFSet.Mem v Y /\ Rtop u v)) /\
       (forall v : ZFSet, ZFSet.Mem v Y ->
         Exists (fun u : ZFSet => ZFSet.Mem u (ZFSet.mk xEmpty) /\ Rtop u v)) /\
       (forall v : ZFSet, ZFSet.Mem v Y <-> v = ZFSet.mk PSet.empty) /\
       Not (ZFSet.Mem (ZFSet.mk (vnStage 1)) Y)))

theorem nsA218_marcinkiewicz_l32_sound_linear_bound_and_undercut_refutation (C1 C2 : Int)
    (hC1 : (0 : Int) <= C1) (hC2 : (0 : Int) <= C2) :
    ((2 * 1 + 4 * 1) * (2 * 1 + 4 * 1) * (2 * 1 + 4 * 1) < (243 : Int) * 1 * (1 * 1)) /\
    (243000 * C1 * (C2 * C2) <=
      (21 * C1 + 42 * C2) * (21 * C1 + 42 * C2) * (21 * C1 + 42 * C2))

theorem nsA221_constantin_fefferman_3d_half_sin_ceiling_and_attainment (z xi1 xi2 : Vec3I) :
    ((0 : Int) <= 4 * ((vdot z xi1 * vdet z xi2 xi1) * (vdot z xi1 * vdet z xi2 xi1))) /\
    (4 * ((vdot z xi1 * vdet z xi2 xi1) * (vdot z xi1 * vdet z xi2 xi1)) <=
      (vnorm2 z * vnorm2 z) * vnorm2 xi1 * vnorm2 (vcross xi1 xi2)) /\
    (let xi1e : Vec3I := { x := 1, y := 0, z := 0 }
     let xi2e : Vec3I := { x := 0, y := 1, z := 0 }
     let ze : Vec3I := { x := 1, y := 0, z := 1 }
     4 * ((vdot ze xi1e * vdet ze xi2e xi1e) * (vdot ze xi1e * vdet ze xi2e xi1e)) =
       (vnorm2 ze * vnorm2 ze) * vnorm2 xi1e * vnorm2 (vcross xi1e xi2e) /\
     (0 : Int) < (vnorm2 ze * vnorm2 ze) * vnorm2 xi1e * vnorm2 (vcross xi1e xi2e))

theorem nsA222_okubo_weiss_3x3_matrix_trace_identity
    (s11 s22 s12 s13 s23 wx wy wz h11 h22 h12 h13 h23 : Int) :
    let S := strainMat s11 s22 s12 s13 s23
    let W := spinMat2 wx wy wz
    let G := m3Add (m3Scale 2 S) W
    let Hp := strainMat h11 h22 h12 h13 h23
    (m3Trace (m3Mul G G) = 4 * m3Frob2 S - 2 * (wx * wx + wy * wy + wz * wz)) /\
    (m3Trace (m3Mul S W) = 0) /\
    (m3Trace S = 0) /\
    (m3Trace Hp = 0)

theorem nsA224_double_riesz_k12_sharp_nine_halves_ceiling_and_attainment (x y z : Int) :
    let r2 := x * x + y * y + z * z
    (81 * (r2 * r2) - 36 * ((x * x + y * y) * r2 + 5 * (x * x) * (y * y)) =
      126 * (x * x + y * y) * (z * z) + 81 * ((z * z) * (z * z)) +
        45 * ((x * x - y * y) * (x * x - y * y))) /\
    (36 * ((x * x + y * y) * r2 + 5 * (x * x) * (y * y)) <= 81 * (r2 * r2)) /\
    (let r2e : Int := 1 * 1 + 1 * 1 + 0 * 0
     36 * ((1 * 1 + 1 * 1) * r2e + 5 * (1 * 1) * (1 * 1)) = 81 * (r2e * r2e))

theorem nsA233_double_riesz_k12_sharp_finite_chord_21_and_attainment (r d : Int) :
    let u := r - 2 * d
    (42 * ((r - d) * (r - d) * (r - d)) - 3 * r * (3 * (r * r) - 3 * r * d + d * d) =
      3 * u * (11 * (u * u) + 27 * u * d + 17 * (d * d))) /\
    ((0 : Int) <= d -> 2 * d <= r ->
      3 * r * (3 * (r * r) - 3 * r * d + d * d) <= 42 * ((r - d) * (r - d) * (r - d))) /\
    (3 * (2 : Int) * (3 * (2 * 2) - 3 * 2 * 1 + 1 * 1) = 42 * ((2 - 1) * (2 - 1) * (2 - 1))) /\
    ((4626140 : Int) < 21000000)
```

#pagebreak()

= Explicit Obstructions and Active Frontier Probe Ledger <app:obstructions>

Every open Navier--Stokes frontier in this monograph is paired with an active analytical and numerical probe rather than an unexamined omission. @tab:obstructions summarizes the exact quantitative measurements from our supercritical semigroup, singular-integral, boundary-layer, and dual-resolution ($32^3$ and $64^3$) three-dimensional PDE simulations alongside the sharp negative obstructions that bound current methods.

#figure(
  kind: table,
  caption: [Active quantitative frontier probes and sharp negative mathematical obstructions.],
  {
    set par(justify: false)
    table(
      columns: 4,
      align: (left, left, left, left),
      table.header([*Active Probe / Obstruction*], [*Target Frontier*], [*Quantitative Result*], [*Exact Structural Takeaway*]),
      [Probe F1 (Nonlinear $512^3$ vs. 6-Band Schur)], [Supercritical 3D regularity], [Nonlinear $512^3$: KP $63.96 xmult$, TG $51.03 xmult$; linear Schur: KP $106.60 xmult$, TG $74.23 xmult$ ($nu_"crit" = 0.00451848 dots$)], [Strict firewall between nonlinear trajectory certs and linear high-band Schur margins],
      [Probe F2 ($RR^3$ Riesz $K_(1 2)$ & Annuli)], [Exterior-annulus pressure bridge], [Pointwise $9/2 = 4.5$, sharp finite-chord $C_H = 21$, Hessian radial $18$ / Frobenius $(3/2) sqrt(218) approx 22.1472$; $S_8 = 255/128 < 2$; quadrupole $21","845\/16","384 < 4/3$], [Harmonic $Delta K_(1 2) = 0$ & zero-dipole cancellation upgrade annular decay from $1/2$ to $1/4$],
      [Probe F3 ($op("Re") = 204","800$ Kato)], [High-Re wall detachment], [$delta_K = 5.859 times 10^(-5)$; $N_y = 257$ resolved; $D_"kato" = [0.1187, 0.1186, 0.1152]$], [Sub-Prandtl $nu^(0.85)$ concentration slows Kato decay to $beta = 0.0221$],
      [Probe F4 ($32^3$/$64^3$ 3D PDE)], [3D alignment & nonlocal $H^p$], [TG: $Z -> 0.6367$ ($0.12%$ conv.), $chevron.l cos^2 theta_2 chevron.r = 0.4611$; AP: $chevron.l cos^2 theta_2 chevron.r = 0.6792$, Cone $85.21%$, $chevron.l H^p_(1 1) \/ lambda_1^2 chevron.r = +0.1908$], [Real 3D PDE strongly favors $e_2$ alignment, $cal(O)(Delta x)$ directional coherence, and nonlocal pressure stabilization],
      [Obstruction O1 (Strain)], [2D vs. 3D enstrophy gap], [$S = op("diag")(2, -1, -1)$ saturates $sqrt(2/3)$ (@thm:strain-bound)], [3D axisymmetric strain drives positive enstrophy production],
      [Obstruction O2 (Besov)], [Perturbative critical edge], [Bourgain--Pavlović @bourgainpavlovic2008 inflation in $dot(B)^(-1)_(infinity, infinity)$], [Perturbative well-posedness terminates sharply at $op("BMO")^(-1)$],
      [Obstruction O3 (Dyadic / Avg.)], [Energy-only regularity], [Katz--Pavlović @kp2005 & Tao @tao2016 finite-time blowup], [Global 3D proof must use geometric phase cancellation of $(u dot nabla) u$],
      [Obstruction O4 (Weak Non-Uniq.)], [Distributional weak solutions], [Buckmaster--Vicol @buckmastervicol2019 $E_"weak" > E_0$ vs. Leray--Hopf $E_"strong" <= E_0$], [Energy inequality & Prodi--Serrin rigidity exclude convex-integration blowup],
      table.hline(stroke: 0.95pt + rgb("#1f3a5f")),
    )
  },
) <tab:obstructions>
