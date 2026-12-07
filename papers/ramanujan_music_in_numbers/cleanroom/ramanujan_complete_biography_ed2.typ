// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Ergentics, LLC — Apache License 2.0
//
// Edition-2 Complete Public & Scientific Biography
// Srinivasa Ramanujan (1887–1920): The Complete 37-Paper Programme (P00–P38),
// SppMathlib v4 Constructive Infinity, ProofOS v1.0 Frontier Discovery,
// Wheeler Self-Hosting Parity & Sovereign Ramanujan Acoustic/AI Synthesis (2026)

#set document(
  title: "Music in Numbers: The Complete Mathematical & Scientific Biography of Srinivasa Ramanujan (1887-1920) — Edition 2",
  author: "Ergentics Open Epistemology & Mathematical Biography Group",
  date: datetime(year: 2026, month: 12, day: 4),
)

// Museum-grade book color palette — warm ivory, Cambridge navy, burnished ochre, deep teal
#let ink = rgb("#1e293b")
#let ink_soft = rgb("#475569")
#let ink_muted = rgb("#64748b")
#let navy = rgb("#1b365d")
#let navy_deep = rgb("#0f172a")
#let gold = rgb("#92400e")
#let gold_bright = rgb("#b45309")
#let teal = rgb("#1f6e75")
#let crimson = rgb("#991b1b")
#let ivory = rgb("#fbf9f4")
#let ivory_warm = rgb("#fffbeb")
#let teal_tint = rgb("#f0fdfa")
#let blue_tint = rgb("#eff6ff")
#let rose_tint = rgb("#fef2f2")
#let rule_col = rgb("#cbd5e1")

#set page(
  paper: "us-letter",
  margin: (top: 0.65in, bottom: 0.64in, left: 0.72in, right: 0.72in),
  header-ascent: 24%,
  footer-descent: 28%,
  header: context {
    let pg = counter(page).get().first()
    if pg > 2 {
      let on_page = query(selector(heading.where(level: 1))).filter(h => h.location().page() == pg)
      if on_page.len() == 0 {
        let prev = query(selector(heading.where(level: 1)).before(here()))
        let ch = if prev.len() > 0 { prev.last().body } else [Srinivasa Ramanujan (1887--1920)]
        set text(size: 7.35pt, fill: ink_muted)
        set par(justify: false)
        grid(
          columns: (1fr, auto),
          column-gutter: 12pt,
          align: (left, right),
          emph(ch),
          [Music in Numbers (Ed. 2) · Srinivasa Ramanujan (1887--1920)],
        )
        v(-5.5pt)
        line(length: 100%, stroke: 0.4pt + rule_col)
      }
    }
  },
  footer: context {
    let pg = counter(page).get().first()
    if pg > 1 {
      set text(size: 7.35pt, fill: ink_muted)
      set par(justify: false)
      line(length: 100%, stroke: 0.4pt + rule_col)
      v(-4.5pt)
      grid(
        columns: (1fr, auto),
        align: (left, right),
        [Copyright (c) 2026 Ergentics, LLC · Straight Apache License 2.0 · Edition 2 (Open Verified)],
        [Page #counter(page).display("1 of 1", both: true)],
      )
    }
  },
)

#set text(font: "New Computer Modern", size: 9.1pt, fill: ink)
#set par(justify: true, leading: 0.55em, spacing: 0.68em)
#show raw.where(block: false): set text(size: 0.89em)
#set heading(numbering: none)
#show heading: set block(sticky: true)

#show heading.where(level: 1): it => {
  block(sticky: true, breakable: false, width: 100%)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #v(2pt)
    #text(weight: "bold", fill: navy_deep, size: 14.3pt)[#it.body]
    #v(2.5pt)
    #line(length: 100%, stroke: 1.05pt + gold_bright)
  ]
  v(4pt)
}

#show heading.where(level: 2): it => {
  v(6.0pt)
  block(sticky: true, breakable: false, width: 100%)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(weight: "bold", fill: navy, size: 10.6pt)[#it.body]
  ]
  v(2pt)
}

#show heading.where(level: 3): it => {
  v(4pt)
  block(sticky: true, breakable: false, width: 100%)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(weight: "bold", fill: rgb("#334155"), size: 9.5pt)[#it.body]
  ]
  v(1.5pt)
}

#show figure.caption: it => {
  set par(justify: false)
  text(size: 7.95pt, fill: ink_soft)[#it]
}

#show outline.entry.where(level: 1): it => {
  v(4.8pt, weak: true)
  text(weight: "bold", fill: navy, size: 9.0pt)[#it]
}

#show outline.entry.where(level: 2): it => {
  text(fill: ink_soft, size: 8.25pt)[#it]
}

// Reusable editorial book components
#let chapter_kicker(label, span) = block(sticky: true, breakable: false, below: 2pt)[
  #set par(justify: false)
  #set text(hyphenate: false)
  #text(size: 7.5pt, weight: "bold", fill: gold, tracking: 0.08em)[#upper(label)]
  #h(6pt)
  #text(size: 7.5pt, fill: ink_muted)[·]
  #h(6pt)
  #text(size: 7.5pt, weight: "bold", fill: teal, tracking: 0.04em)[#span]
]

#let pull_quote(body, attr) = block(
  width: 100%,
  inset: (left: 11pt, right: 9pt, top: 5.5pt, bottom: 5.5pt),
  fill: ivory,
  stroke: (left: 2.8pt + gold_bright),
  breakable: false,
)[
  #set par(justify: false, leading: 0.54em)
  #text(style: "italic", size: 8.9pt, fill: rgb("#334155"))[#body]
  #if attr != none [
    #v(2pt)
    #align(right)[#text(size: 7.85pt, weight: "bold", fill: gold)[--- #attr]]
  ]
]

#let editorial_box(tag, title, accent, bg, body) = block(
  width: 100%,
  inset: (x: 9.5pt, y: 6.0pt),
  radius: 4.5pt,
  fill: bg,
  stroke: (left: 3.2pt + accent, rest: 0.5pt + accent.lighten(55%)),
  breakable: false,
)[
  #block(spacing: 3pt)[
    #set par(justify: false, leading: 0.48em)
    #set text(hyphenate: false)
    #box(fill: accent, inset: (x: 4.8pt, y: 1.6pt), radius: 2pt)[
      #text(fill: white, weight: "bold", size: 6.95pt)[#tag]
    ]
    #h(5pt)
    #text(weight: "bold", fill: accent.darken(15%), size: 8.7pt)[#title]
  ]
  #set par(justify: true, leading: 0.52em)
  #text(size: 8.35pt)[#body]
]

#let capsule_pill(code, year, title) = [
  #box(
    fill: navy,
    inset: (x: 4.6pt, y: 1.5pt),
    radius: 2pt,
    baseline: 12%,
  )[#text(fill: white, weight: "bold", size: 7.45pt, hyphenate: false)[#code · #year]]
  #h(4.5pt)
  *#title*
]

// ============================================================================
// PAGE 1 — DEDICATED MUSEUM-GRADE EDITION-2 TITLE PAGE
// ============================================================================
#block(
  width: 100%,
  height: 100%,
  inset: (x: 24pt, y: 24pt),
  fill: ivory,
  radius: 6pt,
  stroke: (top: 4pt + navy, bottom: 3pt + gold_bright, rest: 0.6pt + rule_col),
)[
  #set par(justify: false)
  #set text(hyphenate: false)

  #align(center)[
    #v(10pt)
    #text(size: 7.35pt, weight: "bold", fill: gold, tracking: 0.10em)[
      THE COMPLETE OPEN-VERIFIED MATHEMATICAL & SCIENTIFIC BIOGRAPHY · EDITION 2
    ]
    #v(9pt)
    #line(length: 44%, stroke: 0.8pt + gold_bright)
    #v(22pt)
    #text(size: 28.5pt, weight: "bold", fill: navy_deep, tracking: -0.01em)[
      Music in Numbers
    ]
    #v(9pt)
    #text(size: 13.4pt, style: "italic", fill: navy)[
      The Life, Thirty-Seven Published Papers, Lost Notebook, \
      and Twenty-First-Century Scientific Legacy of Srinivasa Ramanujan
    ]
    #v(16pt)
    #line(length: 24%, stroke: 1.2pt + teal)
    #v(16pt)
    #block(width: 88%)[
      #text(size: 9.8pt, fill: ink_soft)[
        An expanded Edition-2 biography uniting primary historical scholarship across Erode, Kumbakonam, Cambridge, and Chetput with constructive machine-checked infinity (`SppMathlib v4`), non-explosive frontier discovery (`ProofOS v1.0`), self-hosting compiler fixpoints (`C_2 === C_3`), and live acoustic synthesis on Apple Silicon---honoring genius through rigor rather than myth.
      ]
    ]
  ]

  #v(22pt)

  #align(center)[
    #block(
      width: 94%,
      inset: (x: 15pt, y: 11pt),
      radius: 5pt,
      fill: white,
      stroke: 0.6pt + rule_col,
    )[
      #set text(size: 8.15pt, fill: ink)
      #grid(
        columns: (1fr, 1fr, 1fr),
        row-gutter: 9pt,
        column-gutter: 10pt,
        align: center,
        [#text(weight: "bold", fill: navy, size: 11.8pt)[39 / 39] \ Capsules (`P00` + `P01`--`P37` + `P38`)],
        [#text(weight: "bold", fill: teal, size: 11.8pt)[514 / 800] \ `--trust=0` Lean 4.36.0 (`35` Files)],
        [#text(weight: "bold", fill: gold, size: 11.8pt)[14 · 172 · 37/37] \ `SppMathlib v4` & Internal Palomar],
        [#text(weight: "bold", fill: navy, size: 11.0pt)[`ProofOS 12/12`] \ Wave I Discovery (`15` Sealed / `9` Quarantined)],
        [#text(weight: "bold", fill: teal, size: 11.0pt)[6 / 6 · `C_2 === C_3`] \ 6-Plane Parity & Wheeler Fixpoint],
        [#text(weight: "bold", fill: crimson, size: 11.0pt)[5 / 5 `[OPEN]`] \ Hermetic Stratum III Firewall],
      )
    ]
  ]

  #v(1fr)

  #align(center)[
    #block(width: 88%)[
      #text(style: "italic", size: 9.1pt, fill: rgb("#334155"))[
        "They must be true because, if they were not true, no one would have had the imagination to invent them."
      ] \
      #v(2pt)
      #text(size: 7.9pt, fill: gold)[--- G. H. Hardy, recalling Ramanujan's letter of 16 January 1913]
    ]
    #v(20pt)
    #line(length: 62%, stroke: 0.5pt + rule_col)
    #v(10pt)
    #text(size: 9.4pt, weight: "bold", fill: navy_deep)[
      Ergentics Open Epistemology & Mathematical Biography Group
    ] \
    #v(3pt)
    #text(size: 8.3pt, fill: ink_soft)[
      Edition 2 · December 2026 (First Edition Preserved Frozen) \
      Straight Apache License, Version 2.0 (`SPDX-License-Identifier: Apache-2.0`) · 100% Offline Reproducible
    ]
  ]
]

// ============================================================================
// PAGE 2 — COLOPHON, EDITION-2 SCOPE NOTE & AUTOMATIC TABLE OF CONTENTS
// ============================================================================
#pagebreak()

#block(
  width: 100%,
  inset: (x: 10.5pt, y: 7.5pt),
  radius: 4.5pt,
  fill: ivory,
  stroke: 0.5pt + rule_col,
)[
  #set par(justify: false, leading: 0.50em)
  #set text(size: 7.85pt, fill: ink_soft)
  *Colophon, First-Edition Preservation & Provenance Legend.* Copyright (c) 2026 Ergentics, LLC. Licensed under the *Apache License, Version 2.0* (`SPDX-License-Identifier: Apache-2.0`). Compiled 100% offline with zero network access, zero Python, and fixed deterministic timestamp (`4 December 2026`, `--creation-timestamp 0`). The First Edition (`ramanujan_complete_biography.typ`, `26 pp`, Wave B) remains preserved byte-for-byte; this *Edition 2* carries the full story forward through `SppMathlib v4` (`14` modules, `172` theorems, Bishop `CauchyReal`, Winquist 1969 all-$n$ `mod 11`), `ProofOS v1.0` & Wave I 5-Domain Frontier Discovery, Wave II `Swift++` Stage-2/3 Wheeler DDC (`C_2 === C_3`), and live acoustic/neural synthesis (`SppRamanujanAI` on `LibriTTS-R` & `SppAtelier` `24,444 B` O(1) audio arena). Seven provenance tags keep history, proof, computation, error, and open mystery cleanly separated:
  #v(3.5pt)
  #table(
    columns: (1.05fr, 4.95fr),
    inset: 2.35pt,
    stroke: 0.35pt + rule_col,
    fill: (_, r) => if calc.even(r) { white } else { ivory },
    [*`[HIST-PRIMARY]`*], [Primary-source date, quotation, original notation, or archival citation from Ramanujan's lifetime (1887--1920) and 1927 *Collected Papers*.],
    [*`[MODERN-LIFT]`*], [Post-1920 proof, algebraic reformulation, or mathematical theory lifting Ramanujan's discovery (e.g., Winquist 1969, Deligne 1974, Baxter 1980, Borwein 1987, Zwegers 2002, Vaidyanathan 2014).],
    [*`[KERNEL-CERT]`*], [Unconditional pure-`Init` Lean 4.36.0 (`--trust=0`) theorem (`Stratum I [PROVED]`, zero Mathlib, zero unauthorized axioms).],
    [*`[CLEANROOM-X]`*], [Independent multi-language computational verification (`Stratum II [AUDIT/X]` across C++20, Rust, Swift 6.4, #box[`Swift++`], and offline Z3).],
    [*`[ERRATA]`*], [Permanent Audit-Forward Erratum (`ERR-RAM-01`..`ERR-RAM-05`) isolated non-explosively via Batens Adaptive Logic `(LLL, Omega)`.],
    [*`[OPEN]`*], [Unsolved conjecture hermetically sealed in `Stratum III` (Riemann Hypothesis, Catalan's $G$, Euler's $gamma$, Lehmer's $tau(n) != 0$, general mock-theta/black-hole entropy).],
    [*`[G4N-INF]`*], [Modern scientific-computing or AI engineering hypothesis (`Stratum IV`, benchmarked honestly with transparent baseline wins, never conflated with proof).],
  )
]

#v(6pt)
#outline(
  title: [Contents],
  depth: 2,
  indent: 1.35em,
)

// ============================================================================
// PROLOGUE
// ============================================================================
#pagebreak()
#chapter_kicker("Prologue", "1887–1920 → 2026 Edition 2")
= Prologue — The Clerk Who Heard Music in Numbers

In the spring of 1912, a twenty-four-year-old accounting clerk sat in the Accounts Department of the Madras Port Trust, earning thirty rupees a month---roughly twenty British pounds a year---copying freight ledgers by day and filling thick stitched notebooks with infinite series by lamplight at night. He had no university degree. He had lost two college scholarships because he could not bring himself to study history, physiology, or English composition while elliptic integrals and prime numbers were singing in his head. Yet within six years that clerk, *Srinivasa Ramanujan*, would be elected a Fellow of the Royal Society at age thirty, named the first Indian Fellow of Trinity College, Cambridge, and leave behind thirty-seven published papers plus a leather trunk of loose sheets whose equations still reshape mathematics, signal processing, statistical physics, and computer science more than a century later.

Why does Ramanujan still captivate us in 2026? Not merely because his life is poignant---though few biographies carry such drama, loyalty, exile, and tenderness---but because his mathematics refuses to grow old. The irregular prime `691` that caught his eye in his very first paper in Madras (`P01`, 1911) reappeared five years later inside his modular discriminant (`P18`, 1916), launching a fifty-eight-year quest ended by Pierre Deligne's Fields Medal proof (1974) and blossoming fourteen years after that into *Ramanujan expander graphs*---the mathematically sharpest sparse communication networks known. His integer-valued *Ramanujan sums* (`P21`, 1918) became, ninety-six years later, multiplier-free filter banks detecting periodic rhythms without floating-point trigonometry. His *Rogers--Ramanujan identities* (`P26`, 1919) surfaced inside the exact solution of an interacting two-dimensional crystal lattice (Baxter 1980). And the mysterious *"Mock" $theta.alt$-functions* he sketched on his deathbed in Chetput three months before he died (`P38`, 1920) waited eighty-two years for Sander Zwegers (2002) to unlock their non-holomorphic shadows, which a decade later turned up counting quantum microstates of supersymmetric black holes!

== Why Edition 2 Carries Verification All the Way Into Real Sound and Self-Hosting Silicon
There is a quiet danger in writing about Srinivasa Ramanujan: romantic awe too easily drifts into myth. Popular retellings often detach him from the Indian mentors who recognized and sustained him, blur his own 1911--1920 theorems with proofs invented decades later, misattribute famous formulas (such as crediting Charles Hermite's 1859 near-integer $e^(pi sqrt(163))$ to Ramanujan because of a 1975 April Fools prank), or whisper over his rare mistakes as if genius were tarnished by being human.

This Edition-2 biography follows an older, stricter tradition---what Ada Lovelace's 1843 _Note G_ and modern formal verification both teach: *audit every single formula from primary sources, and never ask a reader to take beauty on faith.* Across all *37 published papers* (`P01`--`P37`) bracketed by his early notebooks and 1913 Hardy letters (`P00`) and his 1920 Deathbed Letter and 1976 Lost Notebook (`P38`)---*39 audited capsules in total*---Edition 1 verified every historical claim against Hardy, Seshu Aiyar, and Wilson's 1927 *Collected Papers*, resolved *37/37* independent peer-review findings (`ACCEPT`), and established six independent verification planes.

Edition 2 completes a remarkable next leap across three dimensions of honesty:
1. *From Finite Tables to Constructive Infinity (`SppMathlib v4` & `37/37` Palomar):* Instead of checking Ramanujan's identities only up to $q^(20)$, our 14-module offline Lean 4.36.0 library (`172` theorems, lifting our monorepo total to *`800` pure-`Init` theorems across `35` files*, with *`514` audited Ramanujan theorems*) proves the *complete all-$n$ `mod 5 / 7 / 11` partition congruence trifecta* (including Emil Winquist's 1969 two-variable identity), builds constructive Bishop quotient real numbers (`CauchyReal`) with zero floating-point axioms, and formalizes five new frontier domains from mock-theta ranks to Erdős--Turán additive combinatorics.
2. *Teaching a Machine to Quarantine Error (`ProofOS v1.0` Discovery):* Inspired directly by the Hardy--Ramanujan partnership, our zero-unsafe `ProofOS v1.0` microkernel ran a 5-domain frontier discovery campaign across `29` structured proposals and Layer-`L5` AI envelopes---sealing `15/15` proved theorems while quarantining `9/9` refuted or hostile conjectures (including Euler's refuted 4th/5th-power conjectures and all `5` historical Ramanujan errata archetypes) with *zero blast radius*.
3. *From Equations to Real Speech, Self-Hosting Compilers & Honest Failure Limits:* We test Ramanujan's expanders (`N = 512..4096`), integer filter banks, and Zwegers shadows not merely on clean synthetic toys, but on real *`LibriTTS-R`* human speech (`24 kHz`), inside an Apple Silicon Metal/DDSP neural audio engine (`24,444 B` zero-allocation streaming arena), and across a self-hosting `Swift++` compiler whose Stage-2 and Stage-3 builds match bit-for-bit (`C_2 === C_3`)---reporting cleanly where classical baselines like dense attention and continuous Fourier transforms still win!

#figure(
  image("../figures/fig21_omnibus_life_to_ai_lineage.svg", width: 95%),
  caption: [One unbroken arc from Erode (1887) to 2026: the biographical journey of Srinivasa Ramanujan across all 39 audited capsules (`P00` + `P01`--`P37` + `P38`), five quarantined historical errata (`ERR-RAM-01`..`ERR-RAM-05`), five mathematical-to-AI translation pillars (`G01`--`G10`), and our hermetic Stratum III `[OPEN]` boundary.],
)

#editorial_box(
  "HOW TO READ THIS EDITION-2 BIOGRAPHY",
  "Human Story First, Backed by Constructive Proof and Real-World Engineering",
  teal,
  teal_tint,
)[
  You do not need a graduate degree in number theory to walk through these pages. Chapters 1 through 5 tell the human story first---Kumbakonam, Madras, Cambridge in wartime, Putney, and Chetput---while opening each mathematical gem clearly enough to see *why* it startled Hardy, Littlewood, Watson, and Deligne. Chapters 6 through 8 then follow those ideas a century onward into real speech waveforms, self-verifying compilers, and constructive proof kernels. Every claim carries transparent tags separating Ramanujan's own discovery (#box[`[HIST-PRIMARY]`]) from modern proofs (#box[`[MODERN-LIFT]`]), kernel certificates (#box[`[KERNEL-CERT]`]), five audited errata (#box[`[ERRATA]`]), honest engineering benchmarks (#box[`[G4N-INF]`]), and five unsolved mysteries sealed strictly as #box[`[OPEN]`].
]

// ============================================================================
// CHAPTER 1 — ERODE, KUMBAKONAM & CARR'S SYNOPSIS (1887-1912)
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 1", "1887–1912 · Capsules P00–P04")
= Chapter 1 — Erode, Kumbakonam & Carr's _Synopsis_ (`1887–1912`)

Srinivasa Ramanujan was born on *22 December 1887* in Erode, in the Madras Presidency of southern India (modern Tamil Nadu), the eldest surviving child of Kuppuswamy Srinivasa Iyengar, a modest cloth merchant's clerk, and Komalatammal, a woman of keen intelligence, strong devotional conviction, and deep musical gifts who sang in the local temple. Shortly after his birth, the family returned to their home on Sarangapani Sannidhi Street in *Kumbakonam*, a vibrant temple town set in the fertile Kaveri delta (`[HIST-PRIMARY]`).

It is impossible to understand Ramanujan faithfully without honoring two truths that sat side by side in his heart without ever colliding. First, he grew up steeped in the South Indian Srivaishnava Iyengar tradition, with deep reverence for the family deity *Goddess Namagiri of Namakkal*. Throughout his life, Ramanujan spoke quietly and sincerely of his spiritual devotion---finding in prayer and contemplation a wellspring of calm, moral purpose, and joy in mathematical harmony, famously remarking to friends that an equation had no meaning for him unless it expressed a thought of God. Second, *faith was never a substitute for work*. Primary eyewitnesses from Kumbakonam, Madras, and Cambridge all describe the same physical scene: Ramanujan bent for hours over a dark stone slate, chalk flying across rows of calculations, erasing intermediate algebra with his elbow until his forearm bruised, and copying only the distilled final formulas into stitched paper notebooks because paper was too dear to spend on scratchwork.

To paint him as a passive mystic receiving effortless visions erases his astonishing discipline; to ignore his devotional world erases the cultural home that gave him resilience through poverty, hunger, and illness. In truth, his genius grew inside both: deep inner serenity joined to relentless, concrete algebraic labor.

== Carr's _Synopsis_ and the Grammar of Discovery (1903–1910)
Around *1903*, while a bright fifteen-year-old at Town High School in Kumbakonam, Ramanujan borrowed a book that bent the arc of his life: *George Shoobridge Carr's* _A Synopsis of Elementary Results in Pure and Applied Mathematics_ (two volumes, 1880 and 1886), checked out for him by a student acquaintance from the library of Government College, Kumbakonam (`[HIST-PRIMARY]`). Carr had been a London tutor coaching undergraduates for the grueling Cambridge Mathematical Tripos; his compendium packed roughly five thousand classical theorems from Euler, Gauss, Legendre, and Jacobi into dense, telegraphic lists with almost no proofs.

For most students, Carr's _Synopsis_ was a dry cram book. For Ramanujan, it became an entire mathematical universe. Working straight through its sections on algebra, continued fractions, trigonometry, and calculus, he proved the statements for himself on his slate and began inventing hundreds of new theorems in Carr's same terse, proof-free style---recording only final formulas in his *Notebooks*. That apprenticeship forged an uncanny mastery of formal series manipulation, infinite products, and numerical experimentation, while leaving him with almost no exposure to modern European textbooks on complex analysis, convergence tests, or epsilons and deltas.

Obsessed wholly by mathematics, Ramanujan failed his non-mathematical First Arts examinations---losing his scholarship at Government College, Kumbakonam in 1904 and stumbling again at Pachaiyappa's College in Madras in 1906--1907. In *July 1909*, following family tradition, he married *Janakiammal*, then a child bride who would later grow into his fiercest caregiver and the quiet guardian of his final papers. With a household to support and no degree, Ramanujan walked the streets of Madras knocking on doors with his frayed green notebooks tucked under his arm, begging only for enough clerical work to buy rice and paper.

== The Indian Mathematical Community That Saw Him Clearly (1910–1912)
Popular legend often skips straight from Kumbakonam poverty to G. H. Hardy's office in Cambridge. Doing so leaves out the generous Indian mathematicians and civil servants who first read Ramanujan's notebooks with care and refused to let his gift vanish (`[HIST-PRIMARY]`):

- *V. Ramaswamy Aiyer*, founder of the Indian Mathematical Society (IMS, 1907), examined Ramanujan's notebooks in Tirukoilur in 1910. Stunned by what he saw, he refused to bury such a mind in a rural taluk clerkship and sent Ramanujan to Madras with letters of introduction.
- *P. V. Seshu Aiyar*, Ramanujan's former Kumbakonam instructor and now Professor at Presidency College, Madras, encouraged him to contribute problems and papers to the brand-new *Journal of the Indian Mathematical Society* (JIMS) and arranged an introduction to IMS President R. Ramachandra Rao.
- *R. Ramachandra Rao*, District Collector of Nellore, interviewed the disheveled young man cautiously at first---then watched in amazement as Ramanujan poured forth elliptic integrals, hypergeometric series, and divergent sums. Rao quietly paid Ramanujan's living stipend out of his own pocket until institutional support could be secured.
- *S. Narayana Iyer*, Chief Accountant at the *Madras Port Trust* and Treasurer of the IMS, became Ramanujan's nightly mathematical companion, sitting slate-to-slate with him on the veranda. On *1 March 1912*, Narayana Iyer placed Ramanujan as a Class III Grade IV clerk in the Accounts Department of the Madras Port Trust (Rs. 30 per month) and enlisted Port Trust Chairman *Sir Francis Spring* and former Trinity Fellow *Sir Gilbert Walker* to secure Ramanujan a two-year University of Madras research scholarship (Rs. 75 per month, beginning May 1913).

== First Sparks From the Notebooks (`P00`) and First Published Voice (`P01`--`P04`)
Even before he wrote to Cambridge, Ramanujan's notebooks and his first four papers in *JIMS* revealed a mind working inside the grand European lineage of Bernoulli, Euler, and Gauss while speaking with an unmistakably original voice.

#capsule_pill("P00", "1911 / 1913", [The Nested Radical and the Constant of a Divergent Series (JIMS Q. 289 & Notebooks)]) \
In 1911, Ramanujan posed a puzzle in *JIMS* (Question 289) that still delights every student who encounters it: find the value of the endless cascade
$ sqrt(1 + 2 sqrt(1 + 3 sqrt(1 + 4 sqrt(dots)))) = 3. $
How does an infinite labyrinth of square roots settle cleanly on the integer `3`? Ramanujan started from a single one-line identity valid for every whole number $n$: $(n + 2)^2 = 1 + (n + 1)(n + 3)$, so $n + 2 = sqrt(1 + (n + 1)(n + 3))$. Starting at $n = 1$ gives $3 = sqrt(1 + 2 dot 4)$; replacing $4$ with $sqrt(1 + 3 dot 5)$, then $5$ with $sqrt(1 + 4 dot 6)$, unfolds the infinite cascade step by step! Our Lean 4.36.0 proofs (`RamanujanM1GenesisLetters.lean`, `t01`--`t09`) prove unconditionally that finite truncations $T_m (0)$ satisfy $1 <= T_m (0) < T_(m+1) (0) < 3$ (strict $1 < T_m (0)$ for $m >= 2$) with quantitative bound $(m + 2)(3 - T_m (0)) <= 6$, and our multi-language oracle (`S00`) checks $|3 - R_(27)| = 5.178 times 10^(-8)$ (`[KERNEL-CERT]`, `[CLEANROOM-X]`).

In those same notebooks and his 1913 letters, Ramanujan startled readers by writing symbolic evaluations like $1 + 2 + 3 + 4 + dots = -1/12$ and $1^3 + 2^3 + 3^3 + dots = 1/120$. Crucially---contrary to breathless internet folklore---Ramanujan was *never* claiming that adding positive integers turns negative! He explicitly explained to Hardy that he was extracting a finite *"constant of the series"* via Euler--Maclaurin summation (`[HIST-PRIMARY]`), an operator now known as Ramanujan summation matching the modern analytic continuation $zeta(-1) = -1/12$ (`[MODERN-LIFT]`). In ordinary arithmetic, partial sums $S(n) = n(n+1)/2$ march strictly to infinity ($12 S(n) + 1 >= 13$ for all $n >= 1$, certified in Lean `t13`--`t15`).

#capsule_pill("P01", "1911", [Some properties of Bernoulli's numbers (JIMS III, 219--234)]) \
At age twenty-three, Ramanujan debuted with a 16-page exploration of the rational Bernoulli numbers---the very sequence Ada Lovelace had tabulated sixty-eight years earlier in her 1843 _Note G_ Analytical Engine program! _(Historical notation note: Ramanujan used 19th-century unsigned indices $B_1^("Ram") = 1/6, B_2^("Ram") = 1/30, dots, B_6^("Ram") = 691/2730$, matching modern signed values $B_(2 k) = (-1)^(k-1) B_k^("Ram")$.)_ Working entirely without European reference books, he independently rediscovered the *von Staudt--Clausen theorem*---explaining why the denominator of $B_(12) = -691/2730$ equals $2730 = 2 dot 3 dot 5 dot 7 dot 13$ (the product of all primes $p$ with $(p - 1) | 12$) and why `6` divides every even Bernoulli denominator---and invented clever *gap-3 lacunary recurrences* using cube roots of unity to cut hand calculation by two-thirds (`t01`--`t05` certifying `B_0..B_12`, `S01` certifying `B_0..B_16`). And look closely at the numerator of $B_(12)$: the irregular prime *`691`*. Remember that number; five years later in Cambridge, it will walk straight back onto the stage in Paper 18!

#editorial_box(
  "AUDIT-FORWARD ERRATUM · ERR-RAM-02 (P01, 1911)",
  "When 174,611 Quietly Factored Into 283 × 617 (Wagstaff 1981)",
  crimson,
  rose_tint,
)[
  In statements (14) and (17) of his very first paper (`P01`, `[HIST-PRIMARY]`), noticing that the reduced numerators of $B_(2 k)\/(2 k)$ for $2 k = 2, 4, dots, 18$ were all `1` or prime (`691`, `3617`, `43867`), Ramanujan conjectured that the reduced numerator of $B_(2 k)\/(2 k)$ is *always* prime. At the very next index, *$2 k = 20$*, exact arithmetic speaks back: $B_(20) = -174,611\/330$, and $174,611 = 283 times 617$ is composite (audited by S. S. Wagstaff Jr. in 1981 and Bruce C. Berndt, `[MODERN-LIFT]`). Logged permanently as `ERR-RAM-02` under Batens Adaptive Logic, isolating this single bold guess leaves his von Staudt--Clausen theorem, gap-3 recurrences, and exact $B_0..B_(16)$ completely intact (`[KERNEL-CERT]`).
]

#figure(
  image("../figures/fig2_bernoulli_and_divisors.svg", width: 94%),
  caption: [From Kumbakonam Bernoulli arithmetic (`P01`) to divisor spikes (`P08`): left, von Staudt--Clausen prime denominators culminating in $B_(12) = -691\/2730$; right, volatile divisor counts $d(n)$ climbing along early highly composite champions to $d(1680) = 40$.],
)

#capsule_pill("P02", "1912", [On question 330 of Professor Sanjana (JIMS IV, 59--61)]) \
Responding to a problem posed by Professor K. J. Sanjana in *JIMS*, Ramanujan evaluated the family of central-binomial odd-power series $S(p) = sum_(k=0)^infinity ((2 k)!)/(4^k (k!)^2) dot 1/(2 k + 1)^p$. Starting from $arcsin x$ and repeatedly applying the logarithmic integral $integral_0^1 f(x)/x d x$, he collapsed intimidating rational series into crystalline constants: $S(1) = pi / 2$, $S(2) = (pi / 2) ln 2$, and $S(3) = pi^3 / 48 + (pi / 4)(ln 2)^2$, alongside their complete Gamma generating function (`t06`--`t10`, `S02`).

#capsule_pill("P03", "1912", [Note on a set of simultaneous equations (JIMS IV, 94--96)]) \
Given $2 n$ power-moment observations $sum_(i=1)^n x_i y_i^(k-1) = a_k$, how do you untangle both the unknown weights $x_i$ and unknown decay rates $y_i$? Instead of wrestling with nonlinear algebra, Ramanujan packed the entire sequence into one rational generating function $F(theta) = sum_(k=1)^infinity a_k theta^(k-1) = sum x_i / (1 - y_i theta) = P(theta) / Q(theta)$, turning a nonlinear tangle into a *linear* Hankel system for the denominator polynomial $Q(theta) = product(1 - y_i theta)$ whose roots immediately hand back the hidden rates $y_i$ (`t11`--`t15`, `S03`). Without knowing Prony (1795) or Padé (1892), the Port Trust clerk rediscovered the algebraic engine behind modern spectral pole extraction, error-correcting codes, and linear state-space models!

#capsule_pill("P04", "1913", [Irregular numbers (JIMS V, 105--106)]) \
In a crisp two-page note (`[HIST-PRIMARY]`), Ramanujan investigated formal Euler products $product_p (1 - a_p)^(-1)$ and separated whole numbers by prime-factor multiplicity---square-free versus non-square-free integers, and odd versus even total prime-factor counts $Omega(n)$---yielding exact reciprocal sums such as $product_p (1 + p^(-2)) = 15\/pi^2$, $product_p (1 + p^(-4)) = 105\/pi^4$, and $sum_("non-sqfree") 1\/n^2 = pi^2\/6 - 15\/pi^2$ (verified across `1..10,000` in Seam `S04`: `6,083` square-free versus `3,917` repeated-factor integers, paired with our `[MODERN-LIFT]` $p_k$-rough sieve monoid in Lean `t16`--`t20`).

// ============================================================================
// CHAPTER 2 — THE LETTER THAT CHANGED MATHEMATICS (1913-1914)
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 2", "1913–1914 · Capsules P00, P05–P10")
= Chapter 2 — The Letter That Changed Mathematics (`1913–1914`)

Encouraged by Seshu Aiyar and Narayana Iyer to seek evaluation from leading European analysts, Ramanujan wrote to three distinguished Cambridge mathematicians. H. F. Baker and E. W. Hobson returned his letters without comment. On *16 January 1913*, Ramanujan posted a third letter from Madras, addressed to *Godfrey Harold Hardy* at Trinity College, Cambridge, enclosing roughly nine pages containing about 120 unproved formulas (`[HIST-PRIMARY]`). Carried across the sea by mail steamer, the envelope landed on Hardy's breakfast table on *31 January 1913*.

#pull_quote(
  ["I beg to introduce myself to you as a clerk in the Accounts Department of the Port Trust Office at Madras on a salary of only £20 per annum. I am now about 23 years of age. I have had no University education but I have undergone the ordinary school course... I have not trodden through the conventional regular course which is followed in a University course, but I am striking out a new path for myself."],
  [Srinivasa Ramanujan to G. H. Hardy, 16 January 1913 `[HIST-PRIMARY]`],
)

At first glance, Hardy wondered whether the untidy sheets from an unknown Indian clerk might be the work of a crank or a clever hoax. Yet after dinner that evening, Hardy and his closest collaborator *J. E. Littlewood* sat down in Trinity rooms to inspect the formulas line by line. Within hours, skepticism turned to astonishment. Some theorems were classical results Ramanujan had rediscovered independently; others were completely wrong; and a final cluster---evaluations of continued fractions, modular equations, and hypergeometric series---defeated Hardy completely. As Hardy famously wrote afterward, those equations *"must be true because, if they were not true, no one would have had the imagination to invent them."*

Hardy replied promptly on *8 February 1913*, asking for proofs and gently probing the bounds of Ramanujan's methods. Ramanujan sent his candid second major letter on *27 February 1913*, confessing his fear of being misunderstood as a lunatic and enclosing still more astonishing identities. At first Ramanujan hesitated to cross the ocean, constrained by orthodox caste taboos and his mother's anxiety; after patient encouragement from friends, his mother's blessing, and the personal visit of Cambridge mathematician *E. H. Neville* in Madras in early 1914, Ramanujan sailed on the *S.S. Nevasa* on *17 March 1914*, arriving in London on *14 April 1914* (`[HIST-PRIMARY]`).

== When Intuition Met Rigor: `ERR-RAM-01` and the Hidden Zeros of $zeta(s)$
To appreciate why Ramanujan and Hardy forged one of history's supreme mathematical partnerships, look honestly at the very flaw Hardy spotted on the opening pages of those 1913 letters. Ramanujan wrote down an expression for $pi(x)$, the count of prime numbers up to $x$---formally recovering both the Prime Number Theorem $pi(x) tilde.op op("li")(x)$ and Riemann's series $R(x) = sum_(n=1)^infinity (mu(n)/n) op("li")(x^(1/n))$ (where principal-value $op("li")(x)$ differs from offset $op("Li")_2 (x) = integral_2^x (d t)\/(ln t)$ by $op("li")(2) approx 1.045$)---while asserting that the discrepancy between $pi(x)$ and his formula was strictly negligible and one-sided (`[HIST-PRIMARY]`).

Why did his astonishing intuition stumble here? Because real-variable manipulation on a slate cannot detect the *complex zeros* $rho = beta + i gamma$ of the Riemann zeta function lying off the real line. Each pair of complex zeros sends an invisible oscillatory ripple $-sum_rho op("li")(x^rho)$ through the distribution of primes. Hardy immediately recognized the missing complex analysis, and in *1914* Littlewood proved that $pi(x) - op("li")(x)$ actually flips sign infinitely often (`[MODERN-LIFT]`)! Even up to $x = 100,000$ (where $pi(10^5) = 9,592$), our clean-room oracle (`S00`, `F02`) tracks the 16-term truncated $pi(x) - R_(16) (x)$ weaving back and forth across zero: $-0.37$ at $1,000$, $+2.03$ at $10,000$, $-13.04$ at $70,000$, and $+4.50$ at $100,000$ (full $R(x)$ gives $-0.31, +2.10, -12.96, +4.59$).

In brittle logic, one error ruins a whole manuscript. Under *Batens Adaptive Logic* (`(LLL, Omega)`, certified in Lean), firing Hardy's complex-analytic abnormality witness quarantines *only* the prime-counting bound (`ERR-RAM-01`, marked `OUT`), leaving every unconditionally true identity sitting on the very next line of the 1913 letters untouched (`IN`). Even more importantly, the episode reveals the soul of the Hardy--Ramanujan partnership: soaring formal imagination disciplined by unforgiving analytic proof. Meanwhile, the sharp error bound $|pi(x) - op("Li")(x)| = O(sqrt(x) log x)$ is equivalent to the *Riemann Hypothesis*---sealed hermetically inside `Stratum III [OPEN]`.

#figure(
  image("../figures/fig4_hardy_letter_batens_errata.svg", width: 94%),
  caption: [Why intuition and rigor needed each other (`ERR-RAM-01`, `P00`): left, prime-counting oscillations invisible to real-variable heuristics; right, Batens Adaptive Logic quarantining only the flawed error bound (`OUT`) while preserving every verified 1913-letter theorem intact (`IN`).],
)

== Squaring the Circle, Modular Equations, and Analytic Mastery (`P05`--`P10`)
Between 1913 and 1915, spanning his final year in Madras and his first year in England, Ramanujan published six papers (`P05`--`P10`) that announce a leap onto the world stage.

#capsule_pill("P05", "1913", [Squaring the circle (JIMS V, 132)]) \
Ferdinand von Lindemann had proved in 1882 that exact straightedge-and-compass squaring of the circle is impossible because $pi$ is transcendental. Accepting that impossibility with graceful wit, Ramanujan presented in this one-page gem (`[HIST-PRIMARY]`) a remarkably simple Euclidean geometric construction realizing Zu Chongzhi's ancient rational convergent
$ pi approx 355 / 113 = 3 + 4^2 / (7^2 + 8^2) = 3.14159292035dots quad (|"err"| approx 2.668 times 10^(-7)). $
Ramanujan closed with a vivid engineering image: *"If the area of the circle be 140,000 square miles, then RD is greater than the true length by about an inch."* Checking his remark in exact arithmetic confirms a side discrepancy of `1.007 inches`!

#capsule_pill("P06", "1914", [Modular equations and approximations to $pi$ (QJM XLV, 350--372)]) \
Composed largely in Madras before he sailed, `P06` was Ramanujan's first paper published in England---and one of the most jaw-dropping computational papers of the twentieth century. First, in §§12--13, he unveiled an even sharper ruler-and-compass quartic construction:
$ pi approx (9^2 + 19^2 / 22)^(1/4) = (2143 / 22)^(1/4) = 3.1415926525826dots quad (|"err"| approx 1.007 times 10^(-9)), $
accurate to *eight decimal places* (`9` significant figures---shrinking the 140,000-square-mile discrepancy to `0.0038 inches`!) because the continued fraction of $pi^4 = [97; 2, 2, 3, 1, 16539, dots]$ hits the colossal partial quotient `16539`.

Then, building on Legendre, Jacobi, and Weber's theory of elliptic integrals and singular moduli, Ramanujan wrote compact algebraic *modular equations*---such as the degree-3 relation $(u v)^(1/4) + ((1 - u)(1 - v))^(1/4) = 1$ for $u = k^2, v = l^2$ (note the fourth roots: replacing $1/4$ by $1/2$ forces the trivial degree-1 equality $u = v$!)---exhibited striking modular near-integers like $e^(pi sqrt(58)) approx 24591257751.99999982$ (noting honestly that the more famous $e^(pi sqrt(163))$ was discovered earlier by *Charles Hermite in 1859*, `[HIST-PRIMARY]`), and unveiled *seventeen super-fast series for $1\/pi$*, crowned by the iconic `9801` formula:
$ 1 / pi = (2 sqrt(2)) / 9801 sum_(k=0)^infinity ((4 k)! (1103 + 26390 k)) / ((k!)^4 396^(4 k)). $
Compare this to the classical Leibniz series $pi / 4 = 1 - 1/3 + 1/5 - dots$, which takes millions of terms to earn six decimal places. Ramanujan's single term $k = 0$ already locks *6 decimal places* (`7` sig figs: `3.14159273...`), two terms ($k = 0, 1$) lock *15 decimal places* (`16` sig figs), three terms lock *23 decimal places* (`24` sig figs), and every new hypergeometric step contracts by at least `99^4 = 96,059,601`, adding nearly *eight brand-new digits* (`log_10(99^4) approx 7.9825`)! Because Ramanujan sketched the modular principles without full proofs, *Jonathan and Peter Borwein (1987)* completed the first rigorous proofs of all seventeen series (`[MODERN-LIFT]`), directly inspiring the *Chudnovsky (1988)* 14-digit-per-term formula used today to compute $pi$ to trillions of digits. In Edition 2, our constructive Bishop quotient `CauchyReal` module (`SppMathlib.Analysis.CauchyReal`) lifts `P05` and `P06` into true constructive real-number limits (`p06FourthRootReal^4 = 2143/22`, `piR * ramanujanInvPiReal = 1`, `[KERNEL-CERT]`).

#figure(
  image("../figures/fig3_pi_superconvergence_p05_p06.svg", width: 94%),
  caption: [A leap of imagination in approximating $pi$ (`P05` & `P06`): comparing classical series and `P05`’s Euclidean $355\/113$ construction (1913) against `P06` §§12--13’s quartic $(2143\/22)^(1\/4)$ (1914) and `P06`’s modular `9801` series (`6/15/23` decimal places = `7/16/24` sig figs for `k = 0, 1, 2`).],
)

Four crisp analytic papers in *JIMS* (1915) complete this transitional chapter (`P07`--`P10`, certified in `RamanujanM1Papers06To10.lean` and `S07`--`S10`):
- #capsule_pill("P07", "1915", [Inverse-tangent integral & Catalan's constant $G$ (JIMS VII, 93--96):]) Establishes the crisp inversion symmetry $op("Ti")_2 (x) - op("Ti")_2 (1/x) = (pi / 2) ln x$ for $op("Ti")_2 (x) = integral_0^x (arctan t) / t d t$ and accelerated series for Catalan's constant $G = op("Ti")_2 (1) approx 0.915965594177dots$ (bracketed constructively via `catalanReal` in `CauchyReal` as `914/1000 < G < 919/1000`, while its irrationality remains strictly `Stratum III [OPEN]`).
- #capsule_pill("P08", "1915", [On the number of divisors of a number (JIMS VII, 131--133):]) Pairs complementary divisors $(k, n/k)$ to prove $d(n) <= 2 sqrt(n)$ and investigates the wild oscillation of $d(n)$ between `2` on primes and surging composite spikes (`d(1680) = 40`)---the three-page overture to his towering Cambridge thesis `P15`.
- #capsule_pill("P09", "1915", [Sum of square roots of natural numbers (JIMS VII, 173--175):]) Derives $sum_(k=1)^n sqrt(k) = (2/3) n^(3/2) + (1/2) sqrt(n) + zeta(-1/2) + 1/(24 sqrt(n)) - dots$ with sharp cubic-difference radical traps pinning the exact Riemann constant $zeta(-1/2) approx -0.207886225$.
- #capsule_pill("P10", "1915", [Infinite cubic product (JIMS VII, 209--211):]) Factors $1 + z^3 = (1 + z)(1 + omega z)(1 + omega^2 z)$ using cube roots of unity ($1 + omega + omega^2 = 0$), canceling the convergence factors in Weierstrass's Gamma product to fold $product_(n=0)^infinity [1 + (x / (a + n d))^3]$ into a closed ratio of Gamma values---specializing at $a = d = x = 1$ to $product_(n=1)^infinity (1 + 1/n^3) = cosh((pi sqrt(3))/2)/pi approx 2.42818979$ (`S10`, `F07`).

// ============================================================================
// CHAPTER 3 — TRINITY COLLEGE IN WARTIME (1914-1917)
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 3", "1914–1917 · Capsules P11–P20")
= Chapter 3 — Trinity College in Wartime (`1914–1917`)

When Srinivasa Ramanujan arrived in Cambridge in *April 1914*---taking rooms first in Bishop's Hostel, then in Whewell's Court, and soon in Great Court at Trinity College---Europe stood barely four months from the First World War (`[HIST-PRIMARY]`). Within a year, the medieval stone quadrangle beneath his windows turned into a drill field for young officers bound for France. Lecture rooms emptied, wartime paper shortages pinched every British mathematical journal, and *J. E. Littlewood* departed to serve as a Second Lieutenant in the Royal Garrison Artillery, computing anti-aircraft ballistic trajectories.

In that strangely hushed wartime Cambridge, *G. H. Hardy* remained at Trinity as Ramanujan's daily partner, critic, and bridge to British academic journals. Their rhythm was austere and intensely productive. Ramanujan worked deep into the night in his rooms, cooking his own strict South Indian vegetarian meals amid worsening wartime food rationing and biting damp English winters, then walking over to Hardy with pages dense with freshly discovered identities to verify, sharpen, and cast into publishable proofs.

By *May 1917*, severe illness---long diagnosed by wartime doctors as tuberculosis, now widely reconsidered by medical historians as hepatic amoebiasis worsened by nutritional deprivation and prolonged isolation---would force Ramanujan into English nursing homes. Yet between 1915 and 1917, inside those quiet wartime rooms, he composed ten extraordinary papers (`P11`--`P20`) that reshaped analytic number theory, modular forms, and quadratic forms forever.

== Integrals, Gauss Sums, and the Seed of a Future Shadow (`P11`--`P14`)
Ramanujan opened his Cambridge publishing run with four radiant analytical memoirs (`RamanujanM2Papers11To15.lean`, seams `S11`--`S14`):
- #capsule_pill("P11", "1915", [Some definite integrals (Messenger XLIV, 10--18):]) Combines Fourier symmetry and Euler's Gamma function to produce crystalline evaluations like $integral_0^infinity (cos(2 n x)) / (cosh(pi x)) d x = 1 / (2 cosh n)$ and $integral_0^infinity (sin(2 n x)) / (sinh(pi x)) d x = (1/2) tanh n$, laying foundations for his Master-Theorem transforms (`S11`).
- #capsule_pill("P12", "1915", [Definite integrals connected with Gauss's sums (Messenger XLIV, 75--85):]) Five years before Louis Mordell made them famous---and *eighty-seven years* before Sander Zwegers used them to unlock Ramanujan's deathbed mock theta functions (`P38`)---Ramanujan studied the quadratic-phase integrals $phi(t) = integral_0^infinity (cos(pi t x^2)) / (cosh(pi x)) d x$ and $psi(t) = integral_0^infinity (sin(pi t x^2)) / (cosh(pi x)) d x$, proving a reciprocal $t <-> 1/t$ inversion law reducing rational $t$ straight to Gauss's 1811 finite *quadratic Gauss sums* $G(p) = sum_(k=0)^(p-1) e^((2 pi i k^2)/p)$ with $|G(p)|^2 = p$ and $G(p)^2 = (-1)^((p-1)/2) p$ (`S12` across all 24 odd primes `<= 97`, `F09`).
- #capsule_pill("P13", "1915", [Summation of a certain series (Messenger XLIV, 157--160):]) Rationalizes $(sqrt(n) + sqrt(n+1))^(-3) = (sqrt(n+1) - sqrt(n))^3 = 4((n+1)^(3/2) - n^(3/2)) - 3(sqrt(n+1) + sqrt(n))$. Telescoping the cubic terms links directly back to Chapter 2's Paper 9 (`P09`), canceling both $N^(3/2)$ and $sqrt(N)$ cleanly to leave $sum_(n=0)^infinity (sqrt(n) + sqrt(n+1))^(-3) = -6 zeta(-1/2) = (3/(2 pi)) zeta(3/2) approx 1.24731735$ (`S13`, error `3.12e-13`).
- #capsule_pill("P14", "1915", [New expressions for Riemann's $xi(s)$ and $Xi(t)$ (QJM XLVI, 253--260):]) Uses Jacobi's theta symmetry $theta(1/x) = sqrt(x) theta(x)$ to derive Mellin--Fourier transforms for Riemann's completed zeta function $xi(s) = xi(1 - s)$ and even critical-line sibling $Xi(t) = Xi(-t)$ (`S14`), while keeping the *Riemann Hypothesis* hermetically sealed in `Stratum III [OPEN]`.

== Climbing the Divisor Mountains: *Highly Composite Numbers* (`P15`)
#capsule_pill("P15", "1915", [Highly composite numbers (PLMS XIV, 347--409 · 1916 Cambridge B.A. by Research)]) \
If prime numbers are the austere atoms of arithmetic---carrying only two divisors, `1` and themselves---what stands at the opposite summit? Expanding his three-page Madras sketch (`P08`) into a monumental 63-page London Mathematical Society memoir, Ramanujan defined a positive integer $N$ to be *highly composite (HCN)* if it possesses strictly more divisors $d(N)$ than every smaller positive integer:
$ 1, 2, 4, 6, 12, 24, 36, 48, 60, 120, 180, 240, 360, 720, 840, 1260, 1680, 2520, dots, "720,720" (d = 240). $
Notice how ancient timekeeping, calendars, and geometry naturally gravitated toward `12`, `24`, `60`, and `360`! Ramanujan's opening structural law (*Theorem 1*) is a diamond any reader can verify mentally in ten seconds. Factor $N = 2^(a_1) dot 3^(a_2) dot 5^(a_3) dots p_k^(a_k)$. Could a smaller prime ever carry a *smaller* exponent than a larger prime, such as $18 = 2^1 dot 3^2$? Never! Swap the exponents to get $12 = 2^2 dot 3^1$: the integer strictly *shrinks* ($12 < 18$), yet its divisor count $(1 + 1)(2 + 1) = (2 + 1)(1 + 1) = 6$ stays *unchanged*! Therefore every highly composite number uses an unbroken prefix of primes starting at `2` with non-increasing exponents $a_1 >= a_2 >= dots >= a_k >= 1$---and Ramanujan proved that the very last exponent is *always `1`*, with only two tiny exceptions in all of infinity: $4 = 2^2$ and $36 = 2^2 dot 3^2$ (`[HIST-PRIMARY]`).

On *18 March 1916*, Cambridge University awarded Ramanujan the degree of *Bachelor of Arts by Research* (the predecessor of the Cambridge Ph.D.) for `P15`. Because wartime paper rationing forced the LMS to trim costs, Ramanujan's concluding section on *Superior Highly Composite Numbers* (maximizing $d(N)/N^epsilon$) was set aside in manuscript until Jean-Louis Nicolas and Guy Robin finally recovered and published it in 1997 (`[MODERN-LIFT]`)! As Chapter 7 explains, `SppMathlib v4` proves `P15` Theorem 1 *universally* directly atop the Fundamental Theorem of Arithmetic and multiplicative `divisorCount` (`Arithmetic.t17`--`t20`, while Seam `S15` exhaustively finds all `38` HCNs through `720,720` and `F10` rejects `18`). RH-conditional sharp bounds on HCN growth remain strictly `Stratum III [OPEN]`.

#figure(
  image("../figures/fig6_highly_composite_p15_staircase.svg", width: 94%),
  caption: [The Highly Composite Staircase (`P15`, `S15`): exhaustive discovery of all `38` divisor record-breakers from `1` to `720,720` ($d = 240$), displaying Theorem 1's non-increasing prime exponents and the lone final-exponent exceptions `4` and `36`.],
)

== The Return of `691` and the Modular Revolution (`P16`--`P18`)
Between 1916 and 1917, Ramanujan pushed deeper into the symmetries uniting infinite series, divisor convolutions, and modular forms (`RamanujanM2Papers16To20.lean`, `S16`--`S18`).

- #capsule_pill("P16", "1916", [On certain infinite series (Messenger XLV, 11--15):]) Evaluates modular hyperbolic series including $sum_(n=1)^infinity coth(pi n) / n^3 = 7 pi^3 / 180$, yielding $zeta(3) = 7 pi^3 / 180 - 2 sum_(n=1)^infinity 1 / (n^3 (e^(2 pi n) - 1))$, where every term drops by $e^(-2 pi) approx 1 / 535$ (`S16`).
- #capsule_pill("P17", "1916", [Some formulae in the analytic theory of numbers (Messenger XLV, 81--84):]) Unveils the gleaming multiplicative Dirichlet convolution $sum_(n=1)^infinity d(n)^2 \/ n^s = zeta(s)^4 \/ zeta(2 s)$ alongside its four-parameter sibling for $sigma_a (n) sigma_b (n)$ (proved in full by *B. M. Wilson in 1922*, `[MODERN-LIFT]`, anticipating Rankin--Selberg $L$-functions). Splitting into primes reduces the infinite sum to the universal polynomial miracle $(1 - X)^4 sum_(k=0)^infinity (k + 1)^2 X^k = 1 - X^2$, proved for *all* degrees in our Lean kernel (`QSeries.t10`, `S17`, `F11`).

#capsule_pill("P18", "1916", [On certain arithmetical functions (TCPS XXII, No. 9, 159--184)]) \
Here rises the structural crown jewel of Ramanujan's Cambridge years---and one of the most consequential papers of twentieth-century mathematics. Writing $P = E_2, Q = E_4, R = E_6$ for the three fundamental Eisenstein series, Ramanujan first discovered a closed differential triangle linking them: $12 q P' = P^2 - Q$, $3 q Q' = P Q - R$, and $2 q R' = P R - Q^2$. Then he turned to the *modular discriminant*
$ Delta(q) = q product_(n=1)^infinity (1 - q^n)^(24) = (Q^3 - R^2) / 1728 = sum_(n=1)^infinity tau(n) q^n = q - 24 q^2 + 252 q^3 - 1472 q^4 + 4830 q^5 - dots $
Staring at the first thirty values of *Ramanujan's tau function* $tau(n)$ computed by hand, he heard three symphonic patterns hidden inside apparent chaos (`[HIST-PRIMARY]`):

1. *The Musical Return of `691` (`P01` 1911 -> `P18` 1916):* Remember the irregular prime `691` sitting inside the numerator of $B_(12) = -691\/2730$ in Ramanujan's very first Madras paper? Five years later in Cambridge, `691` returned verbatim: for *every* positive integer $n >= 1$,
   $ tau(n) equiv sigma_(11) (n) mod 691. $
   Modern modular-form theory (`[MODERN-LIFT]`) reveals why: weight-12 modular forms live in a strictly two-dimensional vector space spanned by $E_(12)$ (carrying $B_(12) = -691\/2730$) and $Delta$, locking the exact relation $441 Q^3 + 250 R^2 = 691 + "65,520" Sigma_(11)$ (`S18` across `1..100`, `F12`).
2. *Multiplicativity & Hecke Harmony:* Ramanujan conjectured $tau(m n) = tau(m) tau(n)$ for coprime $m, n$ and $tau(p^(r+1)) = tau(p) tau(p^r) - p^(11) tau(p^(r-1))$. *Louis Mordell (1917)* proved both within a year, and *Erich Hecke (1937)* lifted the idea into the modern theory of Hecke operators (`[MODERN-LIFT]`).
3. *The Ramanujan Conjecture & Deligne's Wall:* Finally, Ramanujan conjectured that for every prime $p$, $|tau(p)| <= 2 p^(11/2)$. Fifty-eight years later, *Pierre Deligne (1974)* proved it using the Weil conjectures, earning the Fields Medal (`[MODERN-LIFT]`)---and fourteen years after Deligne (seventy-two years after `P18`), *Lubotzky, Phillips, and Sarnak (1988)* and *Margulis (1988)* turned that exact bound into optimal *Ramanujan expander graphs*! Meanwhile, *Lehmer's conjecture*---asking whether $tau(n)$ is *never* zero for any $n >= 1$---remains strictly sealed in `Stratum III [OPEN]`.

#figure(
  image("../figures/fig7_ramanujan_tau_deligne_and_691.svg", width: 94%),
  caption: [From Madras `691` to Deligne's Wall (`P18`, `S18`): left, normalized values $tau(p)\/(2 p^(11/2))$ across all `25` primes $p <= 97$ staying strictly inside $[-1, +1]$; right, the exact structural bridge linking `P01` ($B_(12)$), `P18` ($Delta(q)$), and LPS Ramanujan expander graphs.],
)

== Euler's Constant $gamma$ and Dickson's Missing `15` (`P19`--`P20`)
- #capsule_pill("P19", "1917", [A series for Euler's constant $gamma$ (Messenger XLVI, 73--80):]) Organizes $H_n - gamma$ around the triangular midpoint $m = n(n+1)/2$, canceling odd asymptotic errors cleanly so `n = 100` reaches error `4.219e-15` (and 25 odd-zeta terms hit `1.11e-16` in `S19`), while the irrationality of $gamma approx 0.5772156649dots$ remains strictly `Stratum III [OPEN]`.
- #capsule_pill("P20", "1917", [On the expression of a number as $a x^2 + b y^2 + c z^2 + d u^2$ (PCPS XIX, 11--21):]) Extending Lagrange's 1770 Four-Square Theorem and Euler's four-square product identity, Ramanujan published a list of *55* positive-definite diagonal quaternary quadratic forms asserted to be *universal* (representing every positive integer).

#editorial_box(
  "AUDIT-FORWARD ERRATUM · ERR-RAM-03 (P20, 1917 -> DICKSON 1927)",
  "The Single Missing Fifteen Inside Fifty-Five Quadratic Forms",
  crimson,
  rose_tint,
)[
  In *1927*, American algebraist *Leonard Eugene Dickson* audited all 55 of Ramanujan's forms (`[MODERN-LIFT]`). *Fifty-four* stood completely rock-solid. Only form no. 50---*$(1, 2, 5, 5)$*---had one unforgettable tiny hole: it builds every positive integer in the universe *except `15`*! You can verify it mentally in seconds (and our Lean kernel & offline Z3 solver both certify it universally over all $ZZ^4$): if $x^2 + 2 y^2 + 5 z^2 + 5 u^2 = 15$, then $z^2 + u^2 in {0, 1, 2, 3}$; since `3` is not a sum of two squares, $x^2 + 2 y^2 in {15, 10, 5\}$, and testing $|y| <= 2$ leaves `15, 13, 7, 10, 8, 2, 5, 3`---not a single square! Under Batens Adaptive Logic (`ERR-RAM-03`), isolating `(1, 2, 5, 5)` preserves all 54 universal forms (`IN`), and that lone missing `15` foreshadowed *John Conway and William Schneeberger's 15-Theorem (1993)* (`[MODERN-LIFT]`): any positive-definite integer-matrix quadratic form representing `1, 2, 3, 5, 6, 7, 10, 14, 15` automatically represents *every* positive integer!
]

#figure(
  image("../figures/fig8_dickson_errata_p20_and_gamma.svg", width: 92%),
  caption: [Honest verification in action (`ERR-RAM-03` & `P19`, `S19`--`S20`): left, exhaustive `1..2000` audit of Ramanujan's 55 quaternary forms isolating form no. 50 `(1, 2, 5, 5)` missing only `15` while preserving all `54` valid forms; right, rapid midpoint convergence of `P19` for $gamma$ (`4.219e-15` at `n = 100`).],
)

// ============================================================================
// CHAPTER 4 — ILLNESS, FELLOWSHIP & PARTITION SYMMETRIES (1917-1919)
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 4", "1917–1919 · Capsules P21–P30")
= Chapter 4 — Illness, Fellowship & Partition Symmetries #box[(1917--1919)]

Beginning in *May 1917*, worsening illness moved Srinivasa Ramanujan through a bleak succession of English nursing homes and sanatoria---Cambridge, Wells in Somerset, Matlock in Derbyshire, Fitzroy House, and Colinette House in Putney, London (`[HIST-PRIMARY]`). Isolated from family letters by wartime shipping delays, weakened by chronic fever and abdominal pain, and misunderstood by rigid hospital dietitians who struggled to accommodate his strict vegetarian diet, Ramanujan endured dark periods of loneliness and despair.

Yet two streams of light sustained him: the steady devotion of *G. H. Hardy*---who visited him faithfully (including the famous Putney taxicab visit noting that $1729 = 1^3 + 12^3 = 9^3 + 10^3$ is the smallest positive integer expressible as a sum of two cubes in two distinct ways, a charming window onto his friendship with integers that should never eclipse the towering theorems written beside his sickbed)---and the unmistakable gratitude of the British mathematical community:

- *2 May 1918 — Fellow of the Royal Society (FRS):* Nominated in December 1917 by Hardy, Percy MacMahon, E. W. Hobson, H. F. Baker, T. J. I'A. Bromwich, J. E. Littlewood, and others, Ramanujan was elected Fellow of the Royal Society at age thirty---one of the youngest Fellows in Royal Society history and the second Indian ever elected (after marine engineer Ardaseer Cursetjee in 1841).
- *10 October 1918 — Fellow of Trinity College, Cambridge:* Five months later, Trinity elected Ramanujan to a six-year *Prize Fellowship* carrying no teaching obligations, making him the first Indian Fellow of Trinity College. Hardy later remembered how visibly those two honors lifted Ramanujan's spirits, igniting a radiant surge of discoveries on integer partitions and continued fractions (`P25`--`P30`).

With the Armistice signed, Ramanujan sailed from London on *27 February 1919* and stepped ashore in Bombay on *27 March 1919*, reuniting with Janakiammal and his mother in Madras and Kumbakonam (`[HIST-PRIMARY]`).

== Music Made of Pure Integers: Ramanujan Sums & Primes (`P21`--`P24`)
#capsule_pill("P21", "1918", [On certain trigonometrical sums and their applications (TCPS XXII, No. 13, 259--276)]) \
Take all primitive $q$-th roots of unity around the complex circle, raise each to the $n$-th power, and add them together:
$ c_q (n) = sum_(1 <= k <= q, gcd(k, q) = 1) e^((2 pi i k n) / q) = sum_(d | gcd(q, n)) d mu(q / d) in ZZ. $
At first sight, $c_q (n)$ looks like an irrational tangle of cosines and sines. Yet every imaginary component cancels to zero, leaving an *exact integer*! Even more remarkably, these *Ramanujan sums* are multiplicative in coprime periods $q$ and *mutually orthogonal* across divisors of any period $L$ ($sum_(n=1)^L c_q (n) c_r (n) = L phi(q) delta_(q, r)$), allowing Ramanujan to expand classic arithmetic functions like $sigma_1 (n) = (pi^2 n \/ 6) sum_(q >= 1) c_q (n) \/ q^2$ and $d(n) = -sum_(q >= 1) ((log q) / q) c_q (n)$ as pure integer-wave series (`[HIST-PRIMARY]`). Ninety-six years later, *P. P. Vaidyanathan (2014)* lifted $c_q (n)$ into modern signal processing as *Ramanujan Filter Banks* (`[MODERN-LIFT]`), and `SppMathlib v4` certifies both shifted orthogonality and pure-integer Vaidyanathan Parseval energy conservation *universally for arbitrary period $L$* (`S21`, `F17`).

#figure(
  image("../figures/fig10_ramanujan_sums_p21_orthogonality.svg", width: 94%),
  caption: [Integer-exact harmonic music (`P21`, `S21`): left, divisor-lattice values of $c_q (n) in ZZ$; right, exact `24 x 24` (`576/576`) diagonal orthogonality matrix powering multiplier-free Ramanujan Filter Banks.],
)

#pagebreak()
Three compact analytical jewels accompany `P21` (`S22`--`S24`):
- #capsule_pill("P22 & P23", "1918–1919", [Self-reciprocal `sech` & Mellin--Barnes Gamma integrals (PLMS XVII; JIMS XI, 81--87):]) Proves that $op("sech")(x sqrt(pi / 2))$ is its own Fourier cosine transform (echoing the Gaussian $e^(-x^2/2)$) and evaluates vertical Gamma products $integral_(-infinity)^infinity |Gamma(alpha + i x)|^2 d x = pi Gamma(2 alpha) / 4^(alpha - 1/2)$ (`S22`, `S23`).
- #capsule_pill("P24", "1919", [A proof of Bertrand's postulate (JIMS XI, 181--182):]) In *two pages*, Ramanujan distilled Chebyshev's proof of Bertrand's Postulate (a prime always sits between $n$ and $2 n$) into a gem of elementary elegance---showing $pi(x) - pi(x/2) >= 1, 2, 3, 4, 5, dots$ for all $x >= 2, 11, 17, 29, 41, dots$ Formalized by *Jonathan Sondow (2009)* (`[MODERN-LIFT]`), these thresholds $R_n$ are now known as *Ramanujan primes* ($R_1..R_(10) = 2, 11, 17, 29, 41, 47, 59, 67, 71, 97$, reaching $R_(50) = 641$, verified on our clean-room sieve to `20,000` in `S24`, catching the sharp _Note G_ boundary case $R_4 = 29 = 4 p_4 + 1$ while verifying $2 n ln(2 n) < R_n < 4 n ln(4 n)$ and $p_(2 n) < R_n < p_(3 n)$ for $n >= 2$, `F18`).

== Generosity Toward Rogers, Partition Miracles & the Complete `mod 5 / 7 / 11` Trifecta (`P25`--`P30`)
How many ways $p(n)$ can a positive integer $n$ be broken into positive whole-number pieces? For `4` there are `5` ways (`4`, `3+1`, `2+2`, `2+1+1`, `1+1+1+1`); by `n = 200`, Major Percy MacMahon's heroic hand calculation reached $p(200) = "3,972,999,029,388"$. Scanning MacMahon's table, Ramanujan saw hidden modular music no one in the 170 years since Euler had ever noticed (`[HIST-PRIMARY]`):

#capsule_pill("P25", "1919", [Some properties of $p(n)$, the number of partitions of $n$ (PCPS XIX, 207--210)]) \
Every fifth entry starting at `4` is divisible by `5`, every seventh starting at `5` is divisible by `7`, and every eleventh starting at `6` is divisible by `11`:
$ p(5 n + 4) equiv 0 mod 5, quad p(7 n + 5) equiv 0 mod 7, quad p(11 n + 6) equiv 0 mod 11. $
Combining Euler's pentagonal number theorem $(q; q)_infinity = sum (-1)^k q^(k(3k-1)/2)$, Jacobi's cube $(q; q)_infinity^3 = sum_(m=0)^infinity (-1)^m (2m+1) q^(m(m+1)/2)$, and the mod-$p$ Frobenius congruence $(1 - X)^p equiv 1 - X^p mod p$, Ramanujan proved the `mod 5` and `mod 7` laws transparently, while the deeper `mod 11` law awaited an elementary two-variable product expansion discovered fifty years later by *L. Winquist (1969)* (`[MODERN-LIFT]`). In Edition 2, `SppMathlib v4` (`PartitionCongruences.lean`) proves *all three* congruences---`mod 5`, `mod 7` via Jacobi's cube squared, and `mod 11` via Winquist's 1969 identity---for *every $n in NN$ to infinity with zero finite cutoffs* (`[KERNEL-CERT]`)!

#capsule_pill("P26", "1919", [Proof of certain identities in combinatory analysis (with L. J. Rogers, PCPS XIX, 211--216)]) \
Around 1913, Ramanujan had conjectured two dazzling $q$-series identities without proof; neither Hardy, MacMahon, nor Perron could prove them. Then in late 1917, browsing back volumes of the London Mathematical Society, Ramanujan came upon an utterly forgotten 1894 paper by *Leonard James Rogers* of the University of Leeds---twenty-three years of quiet obscurity already holding complete proofs! Rather than guarding priority, Ramanujan and Hardy wrote warmly to Rogers, brought his neglected brilliance back into the sunlight, and published simplified proofs by *both Rogers and Ramanujan side by side*---one of the noblest acts of scholarly generosity in mathematical history (`[HIST-PRIMARY]`):
$ sum_(n=0)^infinity (q^(n^2)) / (q; q)_n = product_(m=0)^infinity 1 / ((1 - q^(5 m + 1))(1 - q^(5 m + 4))), quad sum_(n=0)^infinity (q^(n^2 + n)) / (q; q)_n = product_(m=0)^infinity 1 / ((1 - q^(5 m + 2))(1 - q^(5 m + 3))). $
Combinatorially, partitions of $n$ whose parts differ by at least `2` match *exactly* the partitions of $n$ into parts ending in `1, 4, 6, 9` (`S26` to $q^(60)$, `F20`). Sixty-one years later, physicist *Rodney J. Baxter (1980)* tripped straight over these identical equations while solving the *2D Hard-Hexagon Model* of interacting lattice gases (`[MODERN-LIFT]`)!

- #capsule_pill("P27", "1920", [A class of definite integrals (QJM XLVIII, 294--310):]) Evaluates the Fourier--Gamma integral $integral_(-infinity)^infinity e^(i xi x) / (Gamma(alpha + x) Gamma(beta - x)) d x = ((2 cos(xi / 2))^(alpha + beta - 2) / Gamma(alpha + beta - 1)) e^(i xi (beta - alpha) / 2)$ on $|xi| < pi$, dropping *identically to zero* for $|xi| >= pi$---a smooth, zero-aliasing bandlimited spectral window (`S27`, `F21`).
- #capsule_pill("P29", "1920", [Algebraic relations between certain infinite products (PLMS XVIII, Rec. 13 Mar. 1919):]) Establishes the degree-5 modular equation for the *Rogers--Ramanujan continued fraction* $R(q)^(-5) - 11 - R(q)^5 = (q; q)_infinity^6 \/ (q (q^5; q^5)_infinity^6)$ and radical evaluations like $R(e^(-2 pi)) = sqrt((5 + sqrt(5))/2) - (sqrt(5) + 1)/2 approx 0.28407904$ (`S29`, `F23`), directly fueling his proof of `P30`.

#editorial_box(
  "AUDIT-FORWARD ERRATUM · ERR-RAM-04 (P28, 1919/1920 -> CHOWLA 1934 & WATSON 1938)",
  "When p(243) Spoke Back Modulo 343 --- and Revealed a Deeper Law",
  crimson,
  rose_tint,
)[
  Emboldened by $5, 7, 11$, Ramanujan announced in `P28` (`[HIST-PRIMARY]`) a grand prime-power conjecture: if $delta = 5^a 7^b 11^c$ and $24 lambda equiv 1 mod delta$, then $delta | p(lambda)$. In *1934*, checking Hansraj Gupta's newly extended partition table at $delta = 7^3 = 343$ (where $lambda = 243$, since $24 dot 243 = 5832 = 17 dot 343 + 1$), *Sarvadaman Chowla* discovered that $p(243) = "133,978,259,344,888" equiv 245 != 0 mod 343$---yet $245 = 5 dot 49$, so *$49 | p(243)$* still held! In *1938*, *G. N. Watson* solved the mystery completely (`[MODERN-LIFT]`): Ramanujan's law holds *verbatim* for every power $5^a$ (`25 | p(99)`, `125 | p(599)`), while for powers of `7` the true exact modulus grows half as fast as *$7^(floor((b + 2)/2))$* (`7, 49, 49, 343, ...`); *A. O. L. Atkin (1967)* completed the proof for all $11^c$ (`121 | p(116)`). Both our Lean kernel and Z3 certify `p(243) % 343 = 245` and `49 | p(243)` cleanly, quarantining ONLY the unrefined $7^b$ ($b >= 3$) clause as `ERR-RAM-04` (`S28`, `F22`).
]

#block(breakable: false)[
  #capsule_pill("P30", "1921", [Congruence properties of partitions (Math. Z. IX, 147--153, posthumous)]) \
  Extracted lovingly by G. H. Hardy from Ramanujan's unpublished manuscripts after his death, Paper 30 unveiled what Hardy called *"Ramanujan's Most Beautiful Identity"*:
  $ sum_(n=0)^infinity p(5 n + 4) q^n = 5 ((q^5; q^5)_infinity^5) / ((q; q)_infinity^6), $
]
alongside its mod-7 companion---an identity whose explicit overall factor of `5` makes $5 | p(5 n + 4)$ shine at a single glance (`S30`, `F24`). Twenty-three years later, Cambridge undergraduate *Freeman Dyson (1944)* defined the *rank* of a partition (`largest part - number of parts`) to explain the mod-5 and mod-7 congruences combinatorially, noticed it fell short at mod 11 (`[1, 2, 1, 1, 0, 1, 1, 0, 1, 1, 2]` at $n = 6$), and prophesied a hidden *crank* finally discovered by *George Andrews and Frank Garvan (1988)* (`[MODERN-LIFT]`)---now proved inside Edition 2's `MockThetaQSeries` module!

#figure(
  image("../figures/fig12_partitions_rogers_chowla_p25_p30.svg", width: 94%),
  caption: [Partitions, Rogers--Ramanujan & Chowla's `p(243)` (`P25`--`P30`, `S25`--`S30`): left, mod-5/7/11 partition congruences and Rogers--Ramanujan gap-2 bijections; right, Chowla (1934) `p(243) % 343 = 245` quarantined cleanly under Batens `(LLL, Omega)` beside Watson's exact $7^(floor((b+2)/2))$ law.],
)

// ============================================================================
// CHAPTER 5 — THE CIRCLE METHOD, TYPICAL PRIMES & THE DEATHBED LETTER
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 5", "1917–1920 · Capsules P31–P38")
= Chapter 5 — The Circle Method, Typical Primes & the Deathbed Letter (`1917–1920`)

Placed together at the climax of the 1927 *Collected Papers* stand the *seven joint Hardy--Ramanujan memoirs* (`P31`--`P37`, 1917--1918)---the creative zenith of one of history's most fruitful scientific partnerships. Within eighteen months, Hardy's crystalline analytic precision and Ramanujan's fearless instinct for infinite series founded two permanent pillars of modern mathematics: *probabilistic number theory* and the *Hardy--Ramanujan Circle Method*.

== Prime Factors Obey a Hidden Bell Curve (`P32`, `P34`, `P35`)
#capsule_pill("P32, P34 & P35", "1917", [The normal number of prime factors & distribution of integers (PLMS XVI; QJM XLVIII)]) \
Pick a whole number $n$ at random and count its distinct prime factors $omega(n)$ (for `12 = 2^2 * 3`, $omega(12) = 2$; for `30 = 2 * 3 * 5`, $omega(30) = 3$). Because primes jump wildly from one integer to the next, nineteenth-century mathematicians assumed $omega(n)$ had no typical size. Hardy and Ramanujan proved the astonishing contrary (`[HIST-PRIMARY]`): *almost every* integer $n$ has roughly $log log n$ distinct prime factors---a number climbing with breathtaking slowness (even around $n = 10^(100)$, $log log n$ is barely `5.4`!)---while `P34` measured exact densities of $k$-almost primes $pi_k (x)$.

Seventeen years later, *Pál Turán (1934)* gave a gleaming one-page second-moment variance proof showing why large deviations from $log log n$ are vanishingly rare (proved universally in `SppMathlib` `Arithmetic`), and *Paul Erdős and Mark Kac (1940)* proved that the fluctuations $(omega(n) - log log n) / sqrt(log log n)$ converge to the *exact Gaussian bell curve* (`[MODERN-LIFT]`)! Across `1..100,000`, our multi-language oracle (`S35`) confirms `mean(omega) = 2.6640` (against `ln ln N + M = 2.7050`), exact $pi_(1..4)(10^5) = {9592, 23378, 25556, 18744}$, and *`72,603 / 99,998` (`72.60%`, `n = 3..100,000`)* within one empirical sample standard deviation (`|(omega - mean)/std| <= 1`, `F26`, `F32`).

#figure(
  image("../figures/fig14_hardy_ramanujan_erdos_kac_p35.svg", width: 94%),
  caption: [From arithmetic chaos to the Gaussian bell curve (`P32`/`P34`/`P35`, `S32`/`S34`/`S35`): exact prime-factor counts across `1..100,000` confirming Turán concentration, empirical 1-sigma coverage (`72.6%`), and exact $k$-almost prime distributions.],
)

== Measuring `p(200)` With Farey Arcs & Rademacher's `sinh` Repair (`P31`, `P33`, `P36`, `P37`)
#capsule_pill("P31, P33 & P36", "1917–1918", [Asymptotic formulae in combinatory analysis — The Circle Method (CR 164; PLMS XVI & XVII, 75--115)]) \
Since Euler in 1748, mathematicians had wondered how fast the partition count $p(n)$ grows and whether analysis could compute it. First announcing the leading exponential law $p(n) tilde.op H(n) = exp(pi sqrt(2 n \/ 3)) \/ (4 n sqrt(3))$ (`P31`, `P33`), Hardy and Ramanujan turned Cauchy's complex contour integral around the unit circle into a surgical *Farey-arc microscope* (`P36`). Dissecting the circle around rational cusps $e^(2 pi i h \/ q)$ using Farey fractions (where every neighboring pair obeys the unimodular rule $b c - a d = 1$, certified universally in `SppMathlib` and across all `491` fractions of $F_(40)$ in `S33`, `F25`) and weighting each denominator $q$ by an oscillatory Kloosterman--Dedekind sum $A_q (n)$, they produced an astonishing formula for $p(n)$.

To put it to an unforgiving real-world test, Hardy and Ramanujan turned to *Major Percy Alexander MacMahon*, who spent roughly a month computing $p(0)..p(200)$ recursively by hand to obtain the thirteen-digit integer *$p(200) = "3,972,999,029,388"$* (`[HIST-PRIMARY]`). When Hardy and Ramanujan plugged $n = 200$ into just the first eight denominators ($q = 1..8$) of their historical 1918 `exp`-kernel sum, it landed at *`3,972,999,029,388.004`*---within *four thousandths of one unit* of MacMahon's thirteen-digit exact count! (In our live 106-bit clean-room oracle `S36`, where $A_7 (200) = 0$, eight nonzero terms at `Q = 9` land within `+0.001323`; `Q = 8` gives `-0.024329`.)

#editorial_box(
  "AUDIT-FORWARD ERRATUM · ERR-RAM-05 (P36, 1918 -> LEHMER 1937 & RADEMACHER 1937/1938)",
  "Why Turning cosh Into sinh Transformed an Asymptotic Miracle Into Exact Convergence",
  crimson,
  rose_tint,
)[
  Hardy and Ramanujan wondered whether summing their `P36` exponential/`cosh` series all the way to $q = infinity$ converged identically to $p(n)$. Announced in *1937* (published *Trans. AMS* 43, 1938), *Derrick Henry Lehmer* proved that the unamended infinite tail actually *diverges* as $q -> infinity$ (our live oracle watches `p_HR(5)` drift to `12.14` instead of `7` at `Q = 200`!). That same year, *Hans Rademacher (1937)* integrated along Farey arcs while replacing the exponential/`cosh` kernel with *$sinh$* (simplifying the path in *1938* via *Ford circles*, `[MODERN-LIFT]`):
  $ p(n) = 1 / (pi sqrt(2)) sum_(q=1)^infinity A_q (n) sqrt(q) d / (d n) (sinh((pi / q) sqrt(2 / 3 (n - 1 / 24))) / sqrt(n - 1 / 24)), $
  eliminating the $1/x$ tail singularity and turning an asymptotic approximation into an *exact, unconditionally convergent infinite series* hitting `p(200)` to error `-0.000066` at `Q = 150` (`Q = 12`: `+0.005611`, `S36`). Under Batens Adaptive Logic (`ERR-RAM-05`), ONLY the unamended infinite-tail expectation is marked `OUT`; Farey unimodularity, finite-cutoff precision, and Rademacher's exact `sinh` series stand unshaken (`F27`, `F28`)!
]

#figure(
  image("../figures/fig15_circle_method_p200_and_rademacher_p36.svg", width: 94%),
  caption: [The Circle Method live on MacMahon's $p(200) = "3,972,999,029,388"$ (`P36`, `S36`): left, Hardy--Ramanujan (`Q = 9`, `+0.001323`) and Rademacher's exact `sinh` repair (`Q = 150`, `-0.000066`); right, Lehmer's 1937 divergence isolated cleanly as `ERR-RAM-05`.],
)

#capsule_pill("P37", "1918", [Coefficients of reciprocal modular functions (Proc. Royal Soc. A XCV, 144--155)]) \
In their final joint paper---completing *37/37* published papers---Hardy and Ramanujan came full circle back to Chapter 3 `P18`’s weight-6 Eisenstein series $E_6 (q) = 1 - 504 sum sigma_5 (n) q^n$. Because $1\/E_6 (q) = 1 + 504 q + "270,648" q^2 + "144,912,096" q^3 + dots$ has simple poles, their Circle-Method residue expansion converges *unconditionally* on its own, matching exact 22-digit $c(8)$ to relative error `6.7e-31` (`S37`, `F29`, `504 | c(n)` certified in Lean).

== Chetput, the 12 January 1920 Deathbed Letter & the Lost Notebook (`P38`)
Returning home to India in March 1919 gravely ill, Ramanujan spent his final months in Kumbakonam, Kodumudi, and finally at *"Gometra" in Chetput (modern Chetpet), Madras*, nursed tirelessly by his wife *Janakiammal* (`[HIST-PRIMARY]`). Wracked by fever and severe pain, unable to leave his bed, he still asked for paper and wrote almost ceaselessly on loose sheets stored inside a leather trunk. On *12 January 1920*---barely three months before his death---he posted his final mathematical letter to G. H. Hardy:

#pull_quote(
  ["I am extremely sorry for not writing you a single letter up to now... I discovered very interesting functions recently which I call 'Mock' $theta.alt$-functions. Unlike the 'False' $theta.alt$-functions (studied partially by Prof. Rogers in his interesting paper) they enter into mathematics as beautifully as the ordinary $theta.alt$-function."],
  [Srinivasa Ramanujan to G. H. Hardy, Chetput, Madras, 12 January 1920 `[HIST-PRIMARY]`],
)

He listed *seventeen mock theta functions* of orders `3, 5, 7`, beginning with the 3rd-order flagship
$ f(q) = sum_(n=0)^infinity (q^(n^2)) / (-q; q)_n^2 = 1 + q - 2 q^2 + 3 q^3 - 3 q^4 + 3 q^5 - 5 q^6 + 7 q^7 - dots $
and the 5th-order pair $f_0 (q) = sum q^(n^2) / (-q; q)_n$, $f_1 (q) = sum q^(n^2 + n) / (-q; q)_n$. Notice something haunting: compare $f_0 (q)$ with Chapter 4 `P26`’s classical Rogers--Ramanujan series $sum q^(n^2) / (q; q)_n$. Flipping a *single minus sign* in the denominator shatters ordinary modular symmetry---yet near every root of unity on $|q| = 1$, Ramanujan perceived that these functions still mimic true modular theta functions with uncanny fidelity!

On *26 April 1920*, Srinivasa Ramanujan passed away at Chetput, Madras, aged just *thirty-two*. His story did not end there. Janakiammal carefully safeguarded the leather trunk of loose sheets and handed them to the University of Madras, which forwarded them to Hardy; Hardy passed them to *G. N. Watson*, whose celebrated 1936 LMS presidential address *"The Final Problem"* proved Ramanujan's 3rd-order mock theta identities (`[MODERN-LIFT]`). Checking Watson's identities coefficient-by-coefficient from scratch under our _Note G_ law caught a subtle transcription trap (dropping the square on $theta.alt_4$) and certified the exact law through $q^(20)$ in Lean and `51/51` through $q^(50)$ in `S38` (`F30`, `F31`):
$ 2 phi(-q) - f(q) = f(q) + 4 psi(-q) = (theta.alt_4 (q)) / (-q; q)_infinity = (theta.alt_4 (q)^2) / (q; q)_infinity = ((q; q)_infinity) / (-q; q)_infinity^2, $
alongside the Andrews--Dragonette asymptotic matching exact `a(50) = -614` to `-613.90` (ratio `1.0002`).

After Watson died in 1965, *Robert Rankin* rescued the loose sheets for *Trinity College's Wren Library* in Cambridge. There they slept quietly in an archival box until *spring 1976*, when American mathematician *George E. Andrews* opened the box and gasped: inside lay *138 loose manuscript pages* containing roughly *600 formulas* from Ramanujan's dying year---instantly christened *Ramanujan's Lost Notebook* (fully proved across five monumental volumes by George E. Andrews and Bruce C. Berndt, 2005--2018)! And eighty-two years after that deathbed letter---eighty-seven years after Paper 12's Mordell integrals---Dutch mathematician *Sander Zwegers (2002)* finally unlocked the hidden architecture of mock theta functions, opening a bridge straight into twenty-first-century physics and computation.

#figure(
  image("../figures/fig16_mock_theta_watson_and_zwegers_p38.svg", width: 94%),
  caption: [From the 12 January 1920 Deathbed Letter to Zwegers (2002) (`P38`, `S38`): left, exact signed $f(q)$ coefficients tracking Andrews--Dragonette (`a(50) = -614` vs `-613.90`); right, _Note G_-verified Watson `51/51` law and harmonic Maass shadow cancellation $H = H^+ + H^-$.],
)

// ============================================================================
// CHAPTER 6 — A CENTURY OF RIPPLES & REAL-WORLD AI SYSTEMS (1920–2026)
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 6", "1920–2026 · Modern Lifts, SppRamanujanAI & SppAtelier DDSP")
= Chapter 6 — A Century of Ripples: From Pure Beauty to Real-World Sound & AI

Srinivasa Ramanujan did not chalk equations onto a Kumbakonam slate to build neural networks, medical scanners, or quantum-gravity models. He pursued mathematical beauty for its own austere radiance. Keeping our *Anti-Anachronism Law* bright and unbroken, everything in this chapter stands clearly marked as either *`[MODERN-LIFT]`* (post-1920 mathematical theorems) or *`[G4N-INF]`* (contemporary engineering translations benchmarked honestly against real-world baselines)---never retrofitted onto Ramanujan's own 1911--1920 pages. Yet across more than a century since his death, five structural themes he uncovered for pure truth have become vibrant instruments for science and technology.

== Four Mathematical Transformations Across a Century (`[MODERN-LIFT]`)
1. *Deligne (1974) & LPS Ramanujan Expanders (1988) — From `P18` to Optimal Sparse Networks:* Fifty-eight years after Paper 18's conjecture $|tau(p)| <= 2 p^(11/2)$, *Pierre Deligne* proved it via the Weil conjectures; fourteen years later (*72* years after `P18`), *Alexander Lubotzky, Ralph Phillips, and Peter Sarnak (1988)* and *Grigory Margulis (1988)* used Deligne's theorem to construct *Ramanujan graphs*---sparse $d$-regular networks whose second eigenvalue hits the sharpest mathematically possible Alon--Boppana threshold $|lambda_2| <= 2 sqrt(d - 1)$. Today Ramanujan expanders guide resilient sparse routing, error-correcting codes, and deterministic attention topologies.
2. *Rodney J. Baxter's Hard-Hexagon Model (1980) — From `P26` to Statistical Physics:* While solving an exact two-dimensional lattice-gas model of interacting molecules on a triangular grid (where no two particles may sit adjacent), Australian physicist *Rodney Baxter* encountered recurrences whose exact solution turned out to be the *Rogers--Ramanujan identities* of 1894 and 1919 (`P26`)! His discovery revealed that gap-constrained partition identities encode exact partition functions in statistical mechanics and conformal field theory.
3. *P. P. Vaidyanathan's Ramanujan Filter Banks (2014) — From `P21` to Multiplier-Free Harmonics:* Ninety-six years after Paper 21, electrical engineer *P. P. Vaidyanathan* proved that Ramanujan sums $c_q (n) in ZZ$ decompose periodic discrete signals into mutually orthogonal *Ramanujan Periodic Subspaces* indexed by divisors $q | L$ using *100% pure integer additions and multiplications*---eliminating floating-point trigonometry for embedded ECG/EEG rhythm monitoring and tandem-repeat detection.
4. *Zwegers's Harmonic Maass Shadows (2002) & Quantum Black Holes (2012) — From `P12` & `P38` to Physics:* Eighty-two years after the Chetput deathbed letter (and eighty-seven years after `P12`), *Sander Zwegers* proved that every mock theta function is the holomorphic half $H^+$ of a weight-$1/2$ *harmonic Maass form* $H = H^+ + H^-$ whose non-holomorphic *shadow* $H^-$ is a Mordell integral. Ten years later, *Atish Dabholkar, Sameer Murthy, and Don Zagier (2012)* discovered that mock modular forms count exact quantum microstates of *supersymmetric black holes* in string theory---while general non-supersymmetric black-hole entropy and deep mock-theta arithmetic mysteries remain strictly `Stratum III [OPEN]`.

== Five-Pillar G4N-to-AI Synthesis & Real-World Scaling (`SppRamanujanAI`, `[G4N-INF]`)
In Milestone 5 (`M5-G4N-AI`, `G01`--`G10`), we unified all five recurring Ramanujan themes into zero-dependency software verified across `2,600` multi-seed Carbon trials (`0x2a0a534f5d132035`, `7`-run `Drift = 0`). Then, in Edition 2's *Wave 4 (`SppRamanujanAI`)*, we put those same kernels onto real-world workloads across `C++20`, `#![forbid(unsafe_code)]` `Rust`, and Zero-Foundation `Swift 6.4` (`SplitMix64 = 0xccb7169cc65784d9`, `Drift = 0`) plus an isolated Apple Silicon Metal MSL expander runner (`0x17ae3220d01f06c0`):

- *Padé `[3/3]` Rational Transcendentals (`W1`, from `P01`, `P06`):* Over `32` seeds x `16,384` points on `[-6, 6]`, range-reduced Padé `[3/3]` hits `5.986e-9` max relative `exp` error and `1.66e-16` / `2.22e-16` reciprocity while running `1.88x` faster than `libm exp` in `C++20` (`2.56x` in `Rust`, `1.62x` in `Swift 6.4`)---though `ldexp` range reduction remains essential (`[2/2]` without it drops to `1.472e-3`).
- *Prony--Hankel Noise Cliff & Dirichlet 4-Tap IIR (`W2`, from `P03`, `P17`):* Closed-form `2x2` Hankel normal equations recover decay poles to `3.945e-4` error at low noise ($sigma = 10^(-4)$) with `32/32` Schur--Cohn stability, yet *honestly break down* at $sigma = 10^(-2)$ (`0.3657`) and $sigma = 0.15$ (`1.1581`). Meanwhile, `P17`’s `4`-tap multiplicative Dirichlet IIR matches a `64`-tap FIR to `RMSE = 6.80e-15` (`3.33x--4.00x` faster), within the strict niche of multiplicative Euler factors.
- *Sparse Expander Attention Across `N = 512..4096` (`W3`, from `P18`, `P15`, `P20`):* Enumerating all `2,448` elements of $op("PSL")_2 (bb(F)_(17))$ yields the exact algebraic Lubotzky--Phillips--Sarnak graph $X^(13,17)$ (`|lambda_2| = 7.0902 <= 2 sqrt(13) = 7.2111`). Across sequence lengths `N = 512..4096` (`d = 16`), deterministic Ramanujan expanders cut attention edges by `31.94x--255.94x`, lower `4`-hop diffusion variance by `5,116x--6,199x` compared to a `16`-regular local ring, and slash latency by `28.3x--225.3x` in `C++20` (`39.9x--343.5x` in `H=16, D=16` Metal CPU fallback), while `P15` HCN block ladders trim padding waste from `38.50%` (powers of `2`) to `17.02%`. *Honest limit:* dense $O(N^2)$ attention wins `1`-hop arbitrary-pair recall (`100.0%` vs `0.39%` at `N = 4096`).
- *Real Human `LibriTTS-R` Speech vs. Integer `c_q(n)` Filter Banks (`W4`, from `P21`, `P27`):* On synthetic integer-period signals (`L = 240`, `q in {10, 15, 20}`), pure-`Int64` Ramanujan filter banks capture `85.38%` top-3 energy vs `28.57%` for Hann DFT (`0` floating-point trig, `0`-drift Parseval). Yet tested honestly on `12` real `24 kHz` *`LibriTTS-R`* human speech utterances (`24` voiced frames, `LibriTTSDigest = 0x6a86e05d2514a187`), real vocal folds vibrate at off-grid continuous frequencies---so *continuous Hann DFT wins on real speech* (`53.31%` vs `37.05%` top-3 concentration and `~20x` faster), while `P27`’s Fourier--Gamma window still delivers `-60.95 dB` sidelobes vs `-31.48 dB` for Hann.
- *Major-Arc Pruning & Zwegers Shadows (`W5`, from `P36`, `P38`):* Retaining `8 / 256` (`3.125%`) coherent Farey major-arc bins captures `99.977%` of spectral energy, and pairing a fast analytical core $H^+$ with a bounded Zwegers shadow $H^-$ drops boundary MSE by `61,529x` under `1e-3` noise (`2.0255e-2 -> 3.2920e-7`), at roughly `2x` inference cost.

#figure(
  image("../figures/fig24_g4n_multiseed_tradeoff_synthesis.svg", width: 92%),
  caption: [Five-pillar G4N-to-AI multi-seed evaluation (`2,600` Carbon trials, `Drift = 0`) and honest trade-off envelope: verified structural wins displayed beside transparent baseline advantages.],
)

== Live Acoustic & Neural Synthesis Inside `SppAtelier` (Apple Silicon & `24,444 B` O(1) Arena)
In Edition 2's Wave II, those same mathematical pillars stepped directly into production MIT-licensed audio synthesis inside `SppAtelier` (`NeuralFoundryRamanujanGpuOru.swift` & `VoiceStationRamanujanOru.swift`), demonstrating how clean mathematical bounds make neural DSP *predictable*:
- *Three-Pillar Neural Audio Architecture (`ramanujan_ddsp_zwegers_oru_v1`, `13,012` Parameters):* Hidden neural layers couple along the deterministic `Cayley(Z_61, d = 8)` Ramanujan expander (`|lambda_2| = 4.3420 <= 5.2915`, `7.62x` sparser than dense layers); acoustic features combine with pure-`Int64` `L = 120` Vaidyanathan `c_q(n)` spectral energies (`0`-drift Parseval across `723/723` offline frames and `5,688/5,688` `LibriTTS-R` frames); and a Zwegers-inspired $H = H^+ + H^-$ residual head passes through a smooth, select-free $C^1$ saturator clamping outputs inside `[-36, +12]` dB (`BIBO` bounded, avoiding `MPSGraph.select` gradient hazards).
- *Dual-Path Apple Silicon `MPSGraph` / Seeded CPU Twin & Docked Streaming (`0` Hot Allocations):* The trainer dispatches native `MPSGraph` Metal GPU autodiff when hardware is accessible and mirrors it identically with a seeded CPU Adam twin inside air-gapped CI (`SplitMix64 = 0x0beb1b2db09fc5d9`, `Drift = 0`), dropping validation RMSE by *`-31.4%`* offline (`9.168 -> 6.285 dB`) and *`-29.8%`* on `LibriTTS-R` (`7.369 -> 5.174 dB`, `0xed242fdbe2d6c25f`), sealing `54,304 B` `.sppweights` cross-checked by Rust (`SHA-256` + `FNV-64`), and docking into a fixed `24,444 B` `VoiceStationRamanujanArena` with `0` hot-loop heap allocations, `0` non-finite samples, and `40/40` Foundry / `22/22` Voice adversarial gates!

#figure(
  image("../figures/fig28_ramanujan_ai_systems_metal_ddsp.svg", width: 95%),
  caption: [From equations to real sound (`SppRamanujanAI` & `SppAtelier`): 3-way `C++20 == Rust == Swift 6.4` scaling (`N = 512..4096`), honest `LibriTTS-R` `c_q(n)` vs. Hann DFT comparison, and live `ramanujan_ddsp_zwegers_oru_v1` (`ValRMSE -31.4%` offline / `-29.8%` `LibriTTS-R`, `24,444 B` O(1) audio arena).],
)

#figure(
  {
    set text(size: 7.45pt)
    set par(justify: false)
    table(
      columns: (1.15fr, 1.95fr, 1.95fr, 0.85fr),
      inset: 2.8pt,
      align: (left, left, left, center),
      stroke: 0.4pt + rule_col,
      fill: (_, r) => if r == 0 { navy } else if calc.odd(r) { ivory } else { white },
      table.header(
        text(fill: white, weight: "bold")[Workload / ORU],
        text(fill: white, weight: "bold")[Verified Structural Win (`[CLEANROOM-X]`)],
        text(fill: white, weight: "bold")[Honest Baseline Win / Limit (`[G4N-INF]`)],
        text(fill: white, weight: "bold")[Stratum III]
      ),
      [Padé `[3/3]` (`W1`)], [`5.986e-9` rel err, `1.66e-16` recip, `1.88x--2.56x` vs `libm`], [`ldexp` range reduction required (`[2/2]` drops to `1.47e-3`)], [`OPEN-02,04`],
      [Prony & `P17` IIR (`W2`)], [Prony `3.945e-4` (`sigma=1e-4`); `4`-tap IIR `RMSE=6.80e-15`], [Prony breaks at `sigma=0.15` (`1.158`); `P17` limited to Euler factors], [`[KERNEL-CERT]`],
      [Expanders (`W3`, `512..4096`)], [`255.94x` edge cut, `5,116x` 4-hop mixing, `225.3x` #box[`C++`] (`N=4096`)], [Dense $O(N^2)$ wins `1`-hop recall (`100%` vs `0.39%`); Pow2 simpler ALU], [`OPEN-01,03`],
      [`LibriTTS-R` `c_q(n)` (`W4`)], [`0` FP trig, `0`-drift `Int64` Parseval, `85.38%` integer-period], [*Hann DFT wins real speech (`53.31%` vs `37.05%`, `~20x` faster)*], [`[KERNEL-CERT]`],
      [Major-Arc & Zwegers (`W5`)], [`99.977%` in `8/256` bins; shadow MSE `61,529x` lower], [Shadow $H^+ + H^-$ doubles inference cost (`~2x`)], [`OPEN-05`],
      [`SppAtelier` DDSP ORU], [`13,012` params: `ValRMSE -31.4%` offline / `-29.8%` `LibriTTS-R`, `24,444 B` O(1)], [Offline CI uses seeded CPU twin when Metal sandboxed], [`OPEN-05`],
    )
  },
  caption: [Consolidated Edition-2 real-world systems and acoustic synthesis trade-off ledger (`SppRamanujanAI` `0xccb7169cc65784d9` & `SppAtelier` `40/40` Foundry / `22/22` Voice SWE).],
)

// ============================================================================
// CHAPTER 7 — FROM FINITE CHECKS TO CONSTRUCTIVE INFINITY: SPPMATHLIB V4
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 7", "SppMathlib v4 (14 Modules, 172 Theorems) · Internal Palomar 37/37")
= Chapter 7 — From Finite Checks to Constructive Infinity (`SppMathlib v4` & Palomar)

How do you honor a mind like Srinivasa Ramanujan in the twenty-first century? Not by repeating unverified stories, and not by checking a formula up to $n = 20$ and calling it proved. Early in our programme, our ten milestone Lean 4.36.0 files (`305` theorems) paired algebraic identities with finite certified prefixes---checking `tau(n) == sigma_11(n) (mod 691)` up to `12`, or `p(5n+4) == 0 (mod 5)` on concrete terms, while our C++20 and Rust oracles swept much further. During independent peer review (`37/37` findings resolved, `ACCEPT`), our referees insisted on a sharper standard: *separate finite witnesses from universal theorems true for every number to infinity.*

That critique launched the multi-wave construction of *`SppMathlib v4`* (`biographies/ramanujan/spp_mathlib/`): a self-contained, fourteen-module offline Lake 5 library compiled purely against Lean 4.36.0's minimal `Init` kernel (`0` Mathlib, `0` external dependencies), housing *`172` reusable theorems* that lift Ramanujan's flagship discoveries---and cleanly refactor all `10/10` original `M1`--`M5` Lean files onto `import SppMathlib`, stripping `4,639` lines of duplicated boilerplate!

== Three Landmark Lifts Into Infinite-Universe Mathematics (`[KERNEL-CERT]`)
1. *Constructive Bishop Real Numbers Without Floating-Point Axioms (`CauchyReal` & `MetricContraction`):* Modern computers approximate real numbers with finite IEEE-754 floats, yet exact analysis demands numbers defined by convergent rational approximations. Inspired by Errett Bishop's constructive analysis, `SppMathlib v4` builds `CauchyReal := Quot CauchyEquiv` from regular dyadic rational Cauchy sequences with modulus $2^(-k)$, proving ordered-field laws, metric completeness, alternating-series convergence, and Banach contraction fixed points---lifting `P05` ($355/113$), `P06` ($(2143/22)^(1/4)$ and `9801` $1/pi$), `P07` (`catalanReal`), and `P36` (`rademacherSinhReal`) into genuine real limits with *zero* floating-point axioms!
2. *The Complete All-$n$ `mod 5 / 7 / 11` Partition Trifecta (`PartitionCongruences`):* Over truly infinite formal power series `FPS := Nat -> Int` (with Cauchy ring laws and Ramanujan's universal Euler-derivative Leibniz rule $D(f g) = D(f) g + f D(g)$), `SppMathlib v4` proves the all-degree Euler Pentagonal Number Theorem, Jacobi's Cube Identity, prime-$p$ Frobenius powers, *all-$n$ `p(5n+4) == 0 (mod 5)`*, *all-$n$ `p(7n+5) == 0 (mod 7)`* via Jacobi's cube squared, and---crowning the trifecta---*all-$n$ `p(11n+6) == 0 (mod 11)`* via Emil Winquist's 1969 two-variable identity (`[MODERN-LIFT]` -> `[KERNEL-CERT]`), with *zero finite cutoffs*!
3. *Universal `P15` HCNs, Arbitrary-Period-$L$ `P21` Parseval & Five Frontier Domains:* `Arithmetic` derives the Fundamental Theorem of Arithmetic and `divisorCount` multiplicativity to prove `P15` Theorem 1 against the textbook `isHCN` definition, alongside arbitrary-period-$L$ `P21` orthogonality and pure-integer Vaidyanathan Parseval energy conservation ($sum_(q|L) ||y_q||^2 = L^2 ||x||^2$). Edition 2 then expands into *five new Wave I frontier modules*: `MockThetaQSeries` (`8` theorems on Dyson rank involution, Andrews--Garvan crank, Bailey pairs, and Zwegers shadows), `ErdosTuranFrontier` (`8` theorems on discrete Cauchy--Schwarz, additive energy, Sidon $B_2$ bounds, and kernel-certified Euler 4th/5th-power counterexamples `ERR-FRONTIER-01`), `LPSFamilies` (`8` theorems on $k$-step contraction and bipartite Alon--Boppana spectra), `MetricContraction` (`6` theorems), and `InfoBounds` (`6` theorems on discrete Total Variation, Markov data-processing inequality, and Pinsker quadratic bounds).

== The Internal Palomar Bar: `37/37` Flagship Challenges & `800` Monorepo Proofs
To make every formal claim transparently auditable by outsiders, our *Internal Palomar Bar* (`biographies/ramanujan/palomar/`) distills *`37/37`* flagship theorems into a human-readable `Challenge.lean` (`632 / 1,000` lines, zero tactic blocks) matched 1-to-1 by `Solution.lean`. Independent statement-fidelity auditing verified non-vacuity across all `37/37` pairs (`6/6` fidelity items resolved -> `[FIDELITY_ACCEPTED]`) and tested `12/12` live sabotage mutations (`PAL-01..12`). Running Lean's strictest `lean --trust=0` transitive axiom auditor across all `26` audited files in the Ramanujan subtree checks *`514` theorems* and *`9,382` kernel declarations* (`800` pure-`Init` Lean theorems across `35` monorepo files) with *zero* unauthorized axioms, backed by our fail-closed `deep_code_audit.sh` (strict `ASan+UBSan`, `35/35` cross-optimization builds, overflow-trapping `--debug` Rust crates, and `10,000/10,000` fuzz probes).

#figure(
  image("../figures/fig25_sppmathlib_v4_cauchy_winquist_dag.svg", width: 95%),
  caption: [From finite prefixes to constructive infinity (`SppMathlib v4`): fourteen self-contained offline Lake 5 modules (`172` pure-`Init` theorems, zero Mathlib) supporting all `10` refactored `M1`--`M5` files (`305` theorems, `-4,639` LOC) and `37/37` Internal Palomar pairs (`514` `--trust=0` Ramanujan theorems / `800` monorepo total).],
)

#figure(
  {
    set text(size: 7.45pt)
    set par(justify: false)
    table(
      columns: (1.65fr, 0.50fr, 3.85fr),
      inset: 2.7pt,
      align: (left, center, left),
      stroke: 0.4pt + rule_col,
      fill: (_, r) => if r == 0 { teal } else if calc.odd(r) { teal_tint } else { white },
      table.header(
        text(fill: white, weight: "bold")[`SppMathlib v4` Layer / Modules],
        text(fill: white, weight: "bold")[Thms],
        text(fill: white, weight: "bold")[Universal & Constructive Theorems Proved (`--trust=0`, Pure `Init`)]
      ),
      [`CommRing` + `Arithmetic` (`2` mods)], [`37`], [`SppOrderedField`, `RatQ`, FTA, `P15` `isHCN` Thm 1, arbitrary-$L$ `P21` orthogonality & Vaidyanathan Parseval],
      [`QSeries` + `PartitionCongruences` (`2` mods)], [`27`], [Infinite `FPS` Cauchy ring, Euler-derivative Leibniz rule, Pentagonal, Jacobi Cube, all-$n$ `mod 5 / 7 / 11` (Winquist 1969)],
      [`RealBracket` + `CauchyReal` (`2` mods)], [`26`], [Zero-float `RatInterval`, Padé `[2/2]` reciprocity, Bishop quotient `CauchyReal` limits for `P05`/`P06`/`P07`/`P36`],
      [`RamanujanGraphs` + `ProofOSCore` + `UnifiedBridge`], [`46`], [Universal Bass--Ihara critical circle, Batens `(LLL, Omega)` quarantine, `CapSet`, `SealedCapsule`, cross-module closure],
      [Wave I Frontier (`5` new modules)], [`36`], [`MockThetaQSeries` (`8`), `ErdosTuranFrontier` (`8`, Sidon $B_2$ & Euler 4th/5th refutations), `LPSFamilies` (`8`), `MetricContraction` (`6`), `InfoBounds` (`6`, TV/DPI/Pinsker)],
    )
  },
  caption: [Complete `14`-module `SppMathlib v4` (`172` theorems) architecture feeding `37/37` Internal Palomar pairs (`632/1,000` lines, `0` unauthorized axioms across `514` Ramanujan / `9,382` declarations).],
)

// ============================================================================
// CHAPTER 8 — PROOFOS V1.0, WHEELER FIXPOINT & CARBON INTEGRITY
// ============================================================================
#pagebreak()
#chapter_kicker("Chapter 8", "ProofOS v1.0 · 6-Plane Parity · Wheeler C_2 === C_3 · Stratum III")
= Chapter 8 — Teaching an Engine to Know Its Limits (`ProofOS v1.0` & Wheeler Parity)

A century ago, Hardy served as Ramanujan's unforgiving sounding board---welcoming bold conjectures while immediately isolating subtle analytic flaws like the 1913 prime-counting error (`ERR-RAM-01`). In Edition 2, we asked: *can software embody that same non-explosive discipline automatically, and verify its own compiler so no hidden toolchain bug can falsify the ledger?*

== `ProofOS v1.0` & the Wave I 5-Domain Frontier Discovery Campaign
Our *`ProofOS v1.0`* formalization microkernel (`frameworks/open_epistemology/proof_os/`, `8` zero-unsafe Rust modules, `0` external crates) turns Batens Adaptive Logic and capability confinement into deterministic systems code (`12/12` sealed capsules, `RootSHA256 = a1db846688a4d38c`, `590` ProofOS Lean, `24/24` hostile pressure tests `PT-01..PT-24`). In our *Wave I 5-Domain Frontier Discovery Campaign* (`biographies/ramanujan/discovery/`), `ProofOS v1.0` triaged `24` structured mathematical proposals and `5` air-gapped Layer-`L5` AI envelopes (`gemini-4-neon`, `models/genie-4`, and `mock`) inside `Drop`-guarded `/tmp` arenas:
- *`15 / 15 SEALED_PROVED` (`StratumI`):* Three new universal theorems per domain across all five domains cleared offline `Z3` (`unsat`), `lean --trust=0`, and `Lean.collectAxioms` (`0` unauthorized axioms).
- *`9 / 9 QUARANTINED_ERRATUM` (`BlastRadius = 0`):* Offline `Z3` automatically discovered and quarantined all `5` classic refuted conjectures---including Frye's Euler 4th-power counterexample ($95800^4 + 217519^4 + 414560^4 = 422481^4$), Lander--Parkin--Selfridge's 5th-power counterexample ($27^5 + 84^5 + 110^5 + 133^5 = 144^5$), Dickson's `15`, Chowla's `p(243) % 343 = 245`, and Rademacher's $cosh(0) - 1$---plus `4` hostile sabotage proposals (`OPEN-01/02` breaches, `L5` self-promotion, and `admit` bypasses) into a SHA-256 hash-chained Batens ledger (`Head = ec1919c22ef5b591`), while preserving every valid companion theorem intact and rejecting `2/2` 1-byte tamper flips and `2/2` hostile `L5` escalations fail-closed!

#figure(
  image("../figures/fig26_proofos_v1_discovery_batens_triage.svg", width: 95%),
  caption: [Non-explosive frontier discovery (`ProofOS v1.0` & Wave I): `15/15 SEALED_PROVED` proposals, `9/9 QUARANTINED_ERRATUM` isolations (`BlastRadius = 0`), `3/3` confined air-gapped `L5` replays vs. `2/2` blocked escalations, and `24/24` hostile kernel pressure tests.],
)

== Sovereign 6-Plane Parity, Native `SppMathlib` & Wheeler Self-Hosting (`C_2 === C_3`)
Computer scientist David A. Wheeler's *Diverse Double-Compiling (2005)* theorem warns that trusting a single compiler leaves room for silent monoculture bugs or Ken Thompson's famous "Trusting Trust" backdoor. Edition 2 defends against monoculture at two distinct levels:
1. *Sovereign 6-Plane Parity (`biographies/ramanujan/parity/` & `epoch_c/stdlib/SppMathlib/`):* Every core mathematical result is cross-checked across *six independent planes*: (1) pure-`Init` Lean 4.36.0 (`--trust=0`), (2) offline `Z3` SMT-LIB2 (`10/10 unsat`, `4/4 sat`, `3/3` non-vacuity flips), (3) dual `C++20` (`clang++ == g++`), (4) zero-unsafe `Rust`, (5) Zero-Foundation `Swift 6.4` (`-O == -Onone`, `PIE`, `0` non-system dylibs, `14/14` SWE, `28/28` hostile CLI), and (6) Native `Swift++` `.spp`/`.sppb` (`9/9` kernel checks `0x7b38bd76d9826927`, `16/16` tri-type MDS, `12/12` `.sppb` cards `CRC-64 = 0xBEB7F9C1CB18B342` verified by Rust `epoch_r` Oracle F with `3/3` tamper drills rejected). Alongside it, the MIT-licensed native `Swift++` stdlib (`epoch_c/stdlib/SppMathlib/`, `5` `.spp` modules) passes `55/55` checks identically across `Zero-LLVM` and `LLVM` backends (`SplitMix64 = 0x1cd5c0aeeae3f09f`, `host_libm = 0`, `12/12` `.sppb` `CRC-64 = 0xE896245F58B27691`).
2. *Wave II Stage-2/3 Self-Hosting Wheeler Fixpoint (`C_2 === C_3`):* Even more deeply, the `Swift++` compiler now compiles its own `7` core compiler passes (`lexer_core` through `arm64_asm_core`) across two completely independent host optimization paths (`Host A -O` vs `Host B -Onone`), reaching a bit-exact Stage-2 == Stage-3 fixpoint (`C_2 === C_3`, `FixpointDrifts = 0`, `22/22` dual-host `.o`/`.bc` artifacts bit-exact), matching `--diff-lexer` (`19/19` modules), `--diff-effects` (`E001`/`E013`), and `--self-hosted-parser-check` (`7/7`), while rejecting `CVE-2021-42574` BiDi Trojans, `25,000`-deep AST recursion bombs (`MAX_AST_DEPTH = 256`), and raw `0xFF 0xFE` POSIX `execve` bytes (`exit(2)`).

#figure(
  image("../figures/fig27_swiftpp_stdlib_stage23_wheeler_fixpoint.svg", width: 95%),
  caption: [Eliminating compiler monoculture: native MIT `epoch_c/stdlib/SppMathlib/` (`55/55` `Zero-LLVM == LLVM`, `12/12` `.sppb` Oracle F cards) paired with Wave II Stage-2/3 Differential Self-Hosting & Dual-Host Wheeler DDC (`C_2 === C_3`, `22/22` `0` drifts).],
)

== Five Quarantined Errata, Hermetic `[OPEN]` Firewall & Carbon Sweeps
Real mathematical honesty never sweeps mistakes under a rug and never pretends finite computers can close open infinite conjectures. The ledger below preserves all *five historical errata* (`ERR-RAM-01..05`) isolated via Batens Adaptive Logic alongside our hermetic `Stratum III [OPEN]` firewall and continuous Carbon Red/Blue adversarial sweeps (`Suite 08`, strict `ASan + UBSan + 12-thread TSan`, `--debug` Rust overflow trapping, and `3,000` multi-seed trials across `45/45` Carbon drills):

#figure(
  {
    set text(size: 7.2pt)
    set par(justify: false)
    table(
      columns: (0.76fr, 0.50fr, 2.02fr, 2.34fr, 1.08fr),
      inset: 2.55pt,
      align: (center, center, left, left, left),
      stroke: 0.4pt + rule_col,
      fill: (_, r) => if r == 0 { navy } else if calc.odd(r) { ivory } else { white },
      table.header(
        text(fill: white, weight: "bold")[Erratum],
        text(fill: white, weight: "bold")[Work],
        text(fill: white, weight: "bold")[Original Historical Claim (`[HIST-PRIMARY]`)],
        text(fill: white, weight: "bold")[Verified Counterexample & Repair],
        text(fill: white, weight: "bold")[Preserved (`IN`)]
      ),
      [*`ERR-RAM-01`*], [`P00`], [1913 Hardy Letters: prime-counting error negligible / one-sided], [Hardy (1913) & Littlewood (1914): complex $zeta$-zeros cause infinite sign changes in $pi(x) - op("li")(x)$], [Nested radical `3`, modular eqs., `P01`--`P10`],
      [*`ERR-RAM-02`*], [`P01`], [1911 §§14/17: reduced numerator of $B_(2k)/(2k)$ always prime], [Wagstaff (1981) / Berndt: fails at $2k = 20$, $B_(20) = -174611/330$, $174611 = 283 times 617$], [von Staudt--Clausen, gap-3 recurrences, `691`],
      [*`ERR-RAM-03`*], [`P20`], [1917: list of `55` universal diagonal quaternary quadratic forms], [Dickson (1927): form no. 50 `(1, 2, 5, 5)` misses `15` (universal over $ZZ^4$ in Lean & Z3); 15-Theorem (1993)], [All `54/55` universal forms & Euler 4-square],
      [*`ERR-RAM-04`*], [`P28`], [1919/20: $24 lambda equiv 1 mod 5^a 7^b 11^c => delta | p(lambda)$], [Chowla (1934): $p(243) = "133,978,259,344,888" equiv 245 mod 343$ ($49 | p(243)$); Watson (1938): $7^(floor((b+2)/2))$], [All $5^a$, $11^c$ (Atkin 1967), $7^1, 7^2$, Watson law],
      [*`ERR-RAM-05`*], [`P36`], [1918: unamended `exp`/`cosh` Circle-Method series converges as $q -> infinity$], [Lehmer (1937/38): infinite tail diverges; Rademacher (1937 Farey / 1938 Ford): exact convergent `sinh` series], [Farey arcs, `p(200)` finite precision, `sinh` law],
    )
  },
  caption: [Complete Audit-Forward Errata Ledger (`ERR-RAM-01`..`ERR-RAM-05`) isolated non-explosively via Batens Adaptive Logic `(LLL, Omega)` across all 39 capsules.],
)

#v(2pt)
#editorial_box(
  "HERMETIC STRATUM III [OPEN] FIREWALL · ZERO BREACHES",
  "Five Great Mysteries That Remain Unsolved Invitations",
  gold,
  ivory_warm,
)[
  Machine-checked proofs (`514` Ramanujan / `800` monorepo Lean theorems), offline Z3 solvers, and multi-language sweeps are extraordinarily powerful---yet knowing where verified knowledge *ends* is the soul of scientific integrity. All five classic unsolved problems touched across Ramanujan's oeuvre remain hermetically sealed inside *Stratum III `[OPEN]`*: (1) the *Riemann Hypothesis* (`P00`, `P14`, `P15`), (2) the *irrationality of Catalan's constant $G$* (`P07`), (3) *Lehmer's conjecture* that $tau(n) != 0$ for every $n >= 1$ (`P18`), (4) the *irrationality of the Euler--Mascheroni constant $gamma$* (`P19`), and (5) *open mock-theta arithmetic and general non-supersymmetric black-hole microstate entropy conjectures* (`P38`). Zero finite computation, self-hosting fixpoint, or AI audio benchmark claims closure of any of these five mysteries.
]

== Continuous Carbon Red/Blue Adversarial Sweeps & Monotonic Integrity
Following Ada Lovelace's _Note G_ maxim that verification tools themselves must be continuously attacked, our permanent *Carbon Adversarial Sweeps* (`biographies/ramanujan/sweeps/` & `.checks/suites/08_carbon_adversarial_sweeps.sh`) hammer every Edition-2 artifact across three complementary axes:
- *Axis I — Deterministic Code, Publication & Firewall Integrity:* Cross-verifies all `16/16` Typst cold double-rebuilt PDFs (`--creation-timestamp 0`, `ColdDrifts = 0`), `32/32` SVGs, `18/18` canonical digests, `5/5` Batens errata, and the `Stratum III [OPEN]` firewall, backed by `18/18` live sabotage drills (`FalseAlarms = 0`).
- *Axis II — Full Sanitizer & Concurrency Pressure:* Compiles all `25/25` production C++20 TUs (including `ramanujan_ed2_forge.cpp`) under strict `ASan + UBSan` AND single-process `12`-thread `ThreadSanitizer` (`0` data races, `Drift = 0`), paired with `3/3` live sanitizer abort canaries, `14/14` `#![forbid(unsafe_code)]` Rust `--debug` overflow-trapping runs, `10,000/10,000` Palomar fuzz probes, and `15/15` hostile runtime/CLI drills (`exit(2)`).
- *Axis III — Probabilistic & Multi-Seed Discipline:* Stress-tests `SplitMix64` across a `6`-stage PRNG battery, `3,000` multi-seed trials (`7/7` suites), `25/25` live paper-claim recomputations, `12/12` statistical sabotage drills (`45/45` total Carbon drills), and `7`-run multi-toolchain telemetry (`Drift = 0`), sealed inside `.checks/` (`200/200` unified SWE, `spp-check dispose --audit` #box[`->`] `ZERO_RESIDUE_CLEAN`).

#figure(
  {
    set text(size: 7.45pt)
    set par(justify: false)
    table(
      columns: (1.55fr, 1.85fr, 2.50fr),
      inset: 2.75pt,
      align: (left, left, left),
      stroke: 0.4pt + rule_col,
      fill: (_, r) => if r == 0 { navy } else if calc.odd(r) { ivory } else { white },
      table.header(
        text(fill: white, weight: "bold")[Verification Dimension],
        text(fill: white, weight: "bold")[Edition 1 (Wave B, `26 pp`)],
        text(fill: white, weight: "bold")[Edition 2 (Waves 4–III, `29 pp`)]
      ),
      [*`SppMathlib` & Palomar*], [`7` modules (`113` thms); `29/29` Palomar (`447` / `733` Lean)], [`14` modules (`172` thms, `CauchyReal`, Winquist `mod 11`); `37/37` Palomar (`514` / `800` Lean across `35` files)],
      [*`ProofOS` & Discovery*], [`12/12` capsules (`523` Lean, `16/16` pressure)], [`ProofOS v1.0` (`590` Lean, `24/24` pressure) + Wave I `15/15` sealed / `9/9` quarantined (`BlastRadius = 0`)],
      [*Compilers & Parity*], [`6/6` Sovereign Planes (`C++20`, Rust, Swift, `.spp`)], [`+` MIT `SppMathlib` `.spp` (`55/55`) & Wave II Stage-2/3 Wheeler fixpoint (`C_2 === C_3`, `22/22` `0` drifts)],
      [*Real Systems & Audio*], [`M5` synthetic 5-pillar engine (`0x2a0a534f5d132035`)], [`+ SppRamanujanAI` (`N = 512..4096`, `LibriTTS-R`) & `SppAtelier` DDSP ORU (`-31.4%`/`-29.8%`, `24,444 B` O(1) arena)],
    )
  },
  caption: [Monotonic progression from Edition 1 (`26 pp`, frozen unmodified) to Edition 2 across proof breadth, error quarantine, compiler self-hosting, and real-world acoustic systems.],
)

#v(2pt)
#editorial_box(
  "VERIFY EVERY NUMBER YOURSELF · 100% OFFLINE · APACHE-2.0",
  "Canonical Digests & Reproducible Offline Commands",
  rgb("#1d4ed8"),
  blue_tint,
)[
  Every proof, figure, oracle, compiler check, and synthesis benchmark in Edition 2 is freely reproducible offline with zero external dependencies and zero network calls. Core verified `SplitMix64` digests: *M1* `0xf704111806d10d0d`, *M2* `0x6296b021fa86d518`, *M3* `0x99107af381b8e19e`, *M4* `0x204ffa49b1b9b16f`, *M5* `0x2a0a534f5d132035`, Plane 6 `.spp` `0x7b38bd76d9826927` (`.sppb` `0xBEB7F9C1CB18B342`), `SppMathlibTest.spp` `0x1cd5c0aeeae3f09f` (`.sppb` `0xE896245F58B27691`), `PalomarReceiptSHA256 = 1ed1f9e3007f9e67759522fc343395c8fd359c2507e2a5fe8c3319fbebfac68e`, Wave I Discovery `ca2f0f2cd6c1cc0f` (`BatensHead = ec1919c22ef5b591`), `ProofOS` `a1db846688a4d38c`, `SppRamanujanAI` `0xccb7169cc65784d9` (`LibriTTS-R` `0x6a86e05d2514a187`, Metal fallback `0x17ae3220d01f06c0`), and `SppAtelier` DDSP `0x0beb1b2db09fc5d9` / `0xed242fdbe2d6c25f`. Run `./biographies/ramanujan/verify_spp_mathlib_e2e.sh`, `discovery/run_frontier_discovery_campaign.sh`, `parity/verify_6plane_parity_e2e.sh`, `systems/verify_ramanujan_systems_e2e.sh`, `epoch_c/Scripts/verify_stage23_selfhosting_e2e.sh`, or `./.checks/hooks/run-all-checks.sh` to audit every claim live.
]

// ============================================================================
// APPENDIX — TIMELINE, 39-CAPSULE GUIDE & UNIFIED BIBLIOGRAPHY
// ============================================================================
#pagebreak()
#chapter_kicker("Appendix", "1887–2026 · Chronology, 39-Capsule Index & Sources")
= Appendix — Chronological Timeline, 39-Capsule Guide & Unified Bibliography

== Reader's Chronological Timeline (1887–2026)
#block(width: 100%)[
  #set text(size: 7.7pt)
  #set par(justify: false)
  #table(
    columns: (0.98fr, 5.72fr),
    inset: 2.1pt,
    stroke: (x: none, y: 0.35pt + rule_col),
    fill: (_, r) => if calc.even(r) { ivory } else { white },
    [*22 Dec. 1887*], [Born in Erode, Madras Presidency (Tamil Nadu), to Kuppuswamy Srinivasa Iyengar and Komalatammal; raised on Sarangapani Sannidhi Street in Kumbakonam `[HIST-PRIMARY]`.],
    [*c. 1903*], [Borrows G. S. Carr's *Synopsis* (1880/1886) while at Town High School, Kumbakonam; begins filling his *Notebooks* from slate calculations (`P00`) `[HIST-PRIMARY]`.],
    [*1904–1909*], [Loses scholarships at Government College, Kumbakonam and Pachaiyappa's College, Madras due to non-mathematical exams; marries Janakiammal (July 1909) `[HIST-PRIMARY]`.],
    [*1910–1912*], [Recognized by V. Ramaswamy Aiyer, P. V. Seshu Aiyar, R. Ramachandra Rao, and S. Narayana Iyer; publishes first paper `P01` (*Bernoulli numbers*, *JIMS*, 1911); appointed Madras Port Trust clerk (1 March 1912, Rs. 30/mo) `[HIST-PRIMARY]`.],
    [*16 & 31 Jan. 1913*], [Posts 9-page letter (approx. 120 formulas) from Madras to G. H. Hardy (16 Jan.); arrives by sea mail at Trinity College (31 Jan.); Hardy & Littlewood recognize extraordinary genius; Hardy replies 8 Feb.; second letter 27 Feb. (`P00`, `ERR-RAM-01`); University of Madras scholarship starts May 1913 `[HIST-PRIMARY]`.],
    [*17 Mar. / 14 Apr. 1914*], [Sails from Madras on *S.S. Nevasa* (17 March) after E. H. Neville's visit; arrives in London (14 April) and settles at Trinity College, Cambridge; publishes `P06` (*Modular equations and approximations to $pi$*) `[HIST-PRIMARY]`.],
    [*18 Mar. 1916*], [Awarded Cambridge B.A. by Research for 63-page *Highly Composite Numbers* (`P15`, 1915); publishes landmark `P18` (*On certain arithmetical functions*, `691` congruence & Ramanujan Conjecture) `[HIST-PRIMARY]`.],
    [*1917–1918*], [Severe illness begins May 1917; composes seven joint Hardy--Ramanujan papers (`P31`--`P37`, Circle Method & normal order of prime factors) alongside `P21` (`c_q(n)`), `P24`--`P29`; elected *Fellow of the Royal Society* (2 May 1918) and *Fellow of Trinity College* (10 October 1918) `[HIST-PRIMARY]`.],
    [*27 Feb. / 27 Mar. 1919*], [Sails home from London (27 Feb.), arrives in Bombay (27 Mar.), reuniting with Janakiammal and family; publishes side-by-side Rogers--Ramanujan proofs (`P26`) `[HIST-PRIMARY]`.],
    [*12 Jan. / 26 Apr. 1920*], [Writes Deathbed Letter on 17 *Mock Theta Functions* from Chetput, Madras (12 Jan., `P38`); passes away in Chetput on 26 April 1920, aged 32. Hardy publishes `P30` (*Most Beautiful Identity*, 1921) and *Collected Papers* (1927) `[HIST-PRIMARY]`.],
    [*1927–1969*], [Historical refinements & lifts: Dickson `ERR-RAM-03` (1927), Chowla `ERR-RAM-04` (1934), Turán (1934), Watson *"The Final Problem"* (1936) & $7^(floor((b+2)/2))$ (1938), Lehmer & Rademacher `ERR-RAM-05` (1937/1938), Hecke (1937), Erdős--Kac (1940), Dyson rank (1944), Atkin $11^c$ (1967), Winquist `mod 11` identity (1969) `[MODERN-LIFT]`.],
    [*1974–1988*], [Deligne Fields Medal proof of `P18` (1974); George E. Andrews discovers 138-page *Lost Notebook* in Trinity's Wren Library (spring 1976); Baxter Hard-Hexagon model (1980); Wagstaff `ERR-RAM-02` (1981); Borwein `P06` proofs (1987); LPS/Margulis Ramanujan graphs, Chudnovsky, & Andrews--Garvan crank (1988) `[MODERN-LIFT]`.],
    [*1993–2018*], [Conway--Schneeberger 15-Theorem (1993); Nicolas--Robin `P15` suppressed sequel (1997); Zwegers harmonic Maass shadow thesis (2002); Sondow Ramanujan primes (2009); Dabholkar--Murthy--Zagier black-hole entropy (2012); Vaidyanathan Ramanujan Filter Banks (2014); Andrews--Berndt 5-vol. *Lost Notebook* completed (2018) `[MODERN-LIFT]`.],
    [*2026 (Ed. 1 & Ed. 2)*], [Complete 39-capsule straight Apache-2.0 formalization & systems arc: `SppMathlib v4` (`14` modules, `172` `--trust=0` proofs incl. Bishop `CauchyReal` & Winquist `mod 11`), `37/37` Palomar (`514` Ramanujan / `800` monorepo theorems), `ProofOS v1.0` (`12/12`, Wave I `15/9` discovery), `6/6` Sovereign Planes + Stage-2/3 Wheeler fixpoint (`C_2 === C_3`), and live `SppRamanujanAI` (`LibriTTS-R`) & `SppAtelier` DDSP ORU (`24,444 B` O(1) arena) `[KERNEL-CERT]` `[CLEANROOM-X]` `[G4N-INF]`.],
  )
]

== Complete 39-Capsule Reader's Guide (`P00`, `P01`–`P37`, `P38`)
Every published paper in Hardy, Seshu Aiyar & Wilson's *Collected Papers* (1927) plus archival bookends `P00` and `P38` is indexed below for quick lookup across chapters and verification scripts:

#block(width: 100%)[
  #set text(size: 6.8pt)
  #set par(justify: false)
  #table(
    columns: (0.48fr, 0.42fr, 2.22fr, 1.38fr, 1.50fr, 0.70fr),
    inset: 1.8pt,
    align: (center, center, left, left, left, center),
    stroke: 0.35pt + rule_col,
    fill: (_, r) => if r == 0 { navy } else if calc.odd(r) { ivory } else { white },
    table.header(
      text(fill: white, weight: "bold")[ID],
      text(fill: white, weight: "bold")[Ch.],
      text(fill: white, weight: "bold")[Work Title / Theme (`[HIST-PRIMARY]`)],
      text(fill: white, weight: "bold")[Primary Source],
      text(fill: white, weight: "bold")[Core Legacy / Verification],
      text(fill: white, weight: "bold")[Tag]
    ),
    [`P00`], [1–2], [Kumbakonam Notebooks & 1913 Hardy Letters], [MSS; Letters Jan/Feb 1913], [Nested radical `3`, `ERR-RAM-01`], [`ERR-01`/`OPEN`],
    [`P01`], [1], [*Some properties of Bernoulli's numbers*], [*JIMS* III (1911), 219--234], [VSC `2730`, prime `691`, `ERR-RAM-02`], [`ERR-02`],
    [`P02`], [1], [*On question 330 of Professor Sanjana*], [*JIMS* IV (1912), 59--61], [Central-binomial series `S(1..3)`], [`[PROVED]`],
    [`P03`], [1], [*Note on a set of simultaneous equations*], [*JIMS* IV (1912), 94--96], [Prony--Hankel rational poles (`W2a`)], [`[PROVED]`],
    [`P04`], [1], [*Irregular numbers*], [*JIMS* V (1913), 105--106], [Euler products, `15/pi^2`, `p_k`-rough], [`[MODERN-LIFT]`],
    [`P05`], [2], [*Squaring the circle*], [*JIMS* V (1913), 132], [Euclidean `355/113` -> `CauchyReal`], [`[PROVED]`],
    [`P06`], [2], [*Modular equations and approximations to $pi$*], [*QJM* XLV (1914), 350--372], [`(2143/22)^(1/4)`, `9801` -> `CauchyReal`], [`[MODERN-LIFT]`],
    [`P07`], [2], [*On the integral $integral_0^x (arctan t)/t d t$*], [*JIMS* VII (1915), 93--96], [`Ti_2(x)` & `catalanReal` (`G`)], [`[OPEN]` (`G`)],
    [`P08`], [2], [*On the number of divisors of a number*], [*JIMS* VII (1915), 131--133], [`d(n) <= 2 sqrt(n)`, prelude to `P15`], [`[PROVED]`],
    [`P09`], [2], [*Sum of the square roots of first $n$ naturals*], [*JIMS* VII (1915), 173--175], [Asymptotic & `zeta(-1/2)` trap], [`[PROVED]`],
    [`P10`], [2], [*On the product $product [1 + (x/(a + n d))^3]$*], [*JIMS* VII (1915), 209--211], [Cubic Gamma product (`2.42818979`)], [`[PROVED]`],
    [`P11`], [3], [*Some definite integrals*], [*Messenger* XLIV (1915), 10--18], [Fourier--Gamma reciprocal kernels], [`[PROVED]`],
    [`P12`], [3], [*Definite integrals connected with Gauss's sums*], [*Messenger* XLIV (1915), 75--85], [Mordell integrals & `|G(p)|^2 = p`], [`[PROVED]`],
    [`P13`], [3], [*Summation of a certain series*], [*Messenger* XLIV (1915), 157--160], [Telescoping `-6 zeta(-1/2)` (`P09`)], [`[PROVED]`],
    [`P14`], [3], [*New expressions for Riemann's $xi(s)$ & $Xi(t)$*], [*QJM* XLVI (1915), 253--260], [Reflection `xi(s)=xi(1-s)`], [`[OPEN]` (RH)],
    [`P15`], [3], [*Highly composite numbers* (Cambridge B.A.)], [*PLMS* XIV (1915), 347--409], [All-`n` FTA/HCN Thm 1 (`SppMathlib v4`)], [`[OPEN]` (RH)],
    [`P16`], [3], [*On certain infinite series*], [*Messenger* XLV (1916), 11--15], [`sum coth(pi n)/n^3 = 7 pi^3/180`], [`[PROVED]`],
    [`P17`], [3], [*Some formulae in analytic theory of numbers*], [*Messenger* XLV (1916), 81--84], [`sum d(n)^2/n^s = zeta(s)^4/zeta(2s)`], [`[MODERN-LIFT]`],
    [`P18`], [3], [*On certain arithmetical functions*], [*TCPS* XXII (1916), 159--184], [`Delta`, `tau`, `691`, Deligne/LPS (`W3`)], [`[OPEN]` (Lehmer)],
    [`P19`], [3], [*A series for Euler's constant $gamma$*], [*Messenger* XLVI (1917), 73--80], [Midpoint series (`4.219e-15` at 100)], [`[OPEN]` (`gamma`)],
    [`P20`], [3], [*Expression as $a x^2 + b y^2 + c z^2 + d u^2$*], [*PCPS* XIX (1917), 11--21], [`54/55` universal + Dickson `15`], [`ERR-03`],
    [`P21`], [4], [*On certain trigonometrical sums*], [*TCPS* XXII (1918), 259--276], [All-`L` `c_q(n)` & `LibriTTS-R` (`W4`)], [`[MODERN-LIFT]`],
    [`P22`], [4], [*Some definite integrals*], [*PLMS* XVII (1918), Rec. 17 Jan.], [Self-reciprocal `sech(x sqrt(pi/2))`], [`[PROVED]`],
    [`P23`], [4], [*Some definite integrals*], [*JIMS* XI (1919), 81--87], [Mellin--Barnes `|Gamma(a+ix)|^2`], [`[PROVED]`],
    [`P24`], [4], [*A proof of Bertrand's postulate*], [*JIMS* XI (1919), 181--182], [Ramanujan primes `R_1..R_50 = 641`], [`[MODERN-LIFT]`],
    [`P25`], [4], [*Some properties of $p(n)$ (partitions)*], [*PCPS* XIX (1919), 207--210], [All-`n` `mod 5/7/11` (Winquist 1969)], [`[PROVED]`],
    [`P26`], [4], [*Proof of certain identities* (with L. J. Rogers)], [*PCPS* XIX (1919), 211--216], [Rogers--Ramanujan -> Baxter 1980], [`[MODERN-LIFT]`],
    [`P27`], [4], [*A class of definite integrals*], [*QJM* XLVIII (1920), 294--310], [Zero-leakage window `|xi| < pi`], [`[PROVED]`],
    [`P28`], [4], [*Congruence properties of partitions*], [*PLMS* XVIII (1920), Rec. 13 Mar.], [Chowla `p(243) % 343 = 245` / Watson], [`ERR-04`],
    [`P29`], [4], [*Algebraic relations between infinite products*], [*PLMS* XVIII (1920), Rec. 13 Mar.], [Continued fraction `R(q)` deg-5 law], [`[PROVED]`],
    [`P30`], [4], [*Congruence properties of partitions* (posthum.)], [*Math. Z.* IX (1921), 147--153], [*Most Beautiful Identity* -> crank], [`[MODERN-LIFT]`],
    [`P31`], [5], [*Une formule asymptotique pour $p(n)$* (w/ Hardy)], [*CR* 164 (1917), 35--38], [Leading partition asymptotic `H(n)`], [`[PROVED]`],
    [`P32`], [5], [*Almost all $n$ have $approx log log n$ primes* (w/ H.)], [*PLMS* XVI (1917), Rec. 14 Dec.], [Normal order of `omega(n)` & `Omega(n)`], [`[PROVED]`],
    [`P33`], [5], [*Asymptotic formulae in combinatory analysis* (w/ H.)], [*PLMS* XVI (1917), Rec. 1 Mar.], [Circle-Method Farey announcement], [`[PROVED]`],
    [`P34`], [5], [*Distribution of integers of various types* (w/ H.)], [*PLMS* XVI (1917), 112--132], [`k`-almost prime densities `pi_k(x)`], [`[PROVED]`],
    [`P35`], [5], [*Normal number of prime factors of $n$* (w/ Hardy)], [*QJM* XLVIII (1917), 76--92], [Turán variance & Erdős--Kac CLT], [`[MODERN-LIFT]`],
    [`P36`], [5], [*Asymptotic formulae in combinatory analysis* (w/ H.)], [*PLMS* XVII (1918), 75--115], [Circle Method `p(200)` & `ERR-RAM-05`], [`ERR-05`],
    [`P37`], [5], [*Coefficients of reciprocal modular functions* (w/ H.)], [*Proc. R. Soc. A* XCV (1918), 144--155], [Exact convergent `1/E_6(q)`, `504|c(n)`], [`[PROVED]`],
    [`P38`], [5], [12 Jan. 1920 Deathbed Letter & 1976 Lost Notebook], [Wren Library MS; Andrews 1976], [17 Mock Thetas, Zwegers, DDSP (`W5b`)], [`Note G`/`OPEN`],
  )
]

== Unified Primary, Historical & Edition-2 Verification Bibliography
#set text(size: 7.2pt)
#set par(justify: false, leading: 0.42em, spacing: 0.27em)

*Primary Archival Sources (`[HIST-PRIMARY]`)* \
[1] G. H. Hardy, P. V. Seshu Aiyar, and B. M. Wilson (eds.), _Collected Papers of Srinivasa Ramanujan_, Cambridge University Press, 1927 (reprinted AMS Chelsea Publishing with commentary by B. C. Berndt, 2000). \
[2] S. Ramanujan, _Letters to G. H. Hardy_ (16 January 1913, 27 February 1913, 12 January 1920) and _The Lost Notebook and Other Unpublished Papers_ (facsimile, Narosa / Springer, 1988); annotated in B. C. Berndt and R. A. Rankin, _Ramanujan: Letters and Commentary_, AMS & LMS, 1995. \
[3] G. H. Hardy, _Ramanujan: Twelve Lectures on Subjects Suggested by His Life and Work_, Cambridge University Press, 1940; G. S. Carr, _A Synopsis of Elementary Results in Pure and Applied Mathematics_, 2 vols., London, 1880--1886.

#v(2pt)
*Biographical Scholarship, Historical Refinements & Modern Lifts (`[MODERN-LIFT]`)* \
[4] R. Kanigel, _The Man Who Knew Infinity: A Life of the Genius Ramanujan_, Scribner, 1991. \
[5] L. E. Dickson, _Quaternary quadratic forms representing all integers_, Amer. J. Math. 49 (1927), 39--56 (`ERR-RAM-03`); S. S. Wagstaff Jr., _Ramanujan's paper on Bernoulli numbers_, J. Indian Math. Soc. 45 (1981), 49--65 (`ERR-RAM-02`). \
[6] S. Chowla, _Congruence properties of partitions_, J. London Math. Soc. 9 (1934), 247 (`ERR-RAM-04`); G. N. Watson, _Ramanujans Vermutung über Zerfällungsanzahlen_, J. Reine Angew. Math. 179 (1938), 97--128; A. O. L. Atkin, _Proof of a conjecture of Ramanujan_, Glasgow Math. J. 8 (1967), 14--32; L. Winquist, _An elementary proof of $p(11m+6) equiv 0 (mod 11)$_, J. Combin. Theory 6 (1969), 56--59. \
[7] P. Turán, _On a theorem of Hardy and Ramanujan_, J. London Math. Soc. 9 (1934), 274--276; P. Erdős and M. Kac, _The Gaussian law of errors in the theory of additive number theoretic functions_, Amer. J. Math. 62 (1940), 738--742. \
[8] D. H. Lehmer, _On the series for the partition function_, Trans. AMS 43 (1938), 271--295 (`ERR-RAM-05`); H. Rademacher, _On the partition function $p(n)$_, Proc. London Math. Soc. (2) 43 (1937), 241--254, and _On the expansion of the partition function in a series_, Ann. of Math. 39 (1938), 433--438. \
[9] G. N. Watson, _The Final Problem: An account of the mock theta functions_, J. London Math. Soc. 11 (1936), 55--80; G. E. Andrews and B. C. Berndt, _Ramanujan's Lost Notebook_, Parts I--V, Springer, 2005--2018; F. J. Dyson, _Eureka_ 8 (1944), 10--15; G. E. Andrews and F. G. Garvan, Bull. AMS 18 (1988), 167--171. \
[10] P. Deligne, _La conjecture de Weil. I_, Publ. Math. IHÉS 43 (1974), 273--307; A. Lubotzky, R. Phillips, and P. Sarnak, _Ramanujan graphs_, Combinatorica 8 (1988), 261--277; G. A. Margulis, Probl. Inf. Transm. 24 (1988), 39--46. \
[11] R. J. Baxter, J. Phys. A 13 (1980), L61--L70; J. M. Borwein and P. B. Borwein, _Pi and the AGM_, Wiley, 1987; J.-L. Nicolas and G. Robin (eds.), Ramanujan J. 1 (1997), 119--153; D. A. Wheeler, _Countering Trusting Trust through Diverse Double-Compiling_, ACSAC 2005. \
[12] S. P. Zwegers, _Mock Theta Functions_, Ph.D. thesis, Universiteit Utrecht, 2002; J. Sondow, Amer. Math. Monthly 116 (2009), 630--635; A. Dabholkar, S. Murthy, and D. Zagier, _Quantum black holes, wall crossing, and mock modular forms_, 2012; P. P. Vaidyanathan, IEEE Trans. Signal Process. 62 (2014), 4145--4168.

#v(2pt)
*Open-Source Apache-2.0 & MIT Edition-2 Verification Corpus (`[KERNEL-CERT]` / `[CLEANROOM-X]` / `[G4N-INF]`)* \
[13] Ergentics Open Epistemology & Sovereign Systems Corpus: `biographies/ramanujan/{README.md, AGENTS.md, spp_mathlib/, palomar/, discovery/, parity/, systems/, sweeps/, forge/ramanujan_ed2_forge.cpp}` (Apache-2.0), `frameworks/open_epistemology/proof_os/` (`ProofOS v1.0`, Apache-2.0), `epoch_c/{stdlib/SppMathlib/, Scripts/verify_stage23_selfhosting_e2e.sh, Sources/SppAtelier/}` (MIT), and companion Edition-2 technical monograph `biographies/ramanujan/internal_monograph/ramanujan_complete_monograph_ed2.typ`.

#v(4pt)
#block(
  width: 100%,
  inset: (x: 11pt, y: 6.2pt),
  radius: 4.5pt,
  fill: ivory,
  stroke: (top: 1.2pt + gold_bright, bottom: 1.2pt + navy),
  breakable: false,
)[
  #set par(justify: true, leading: 0.52em)
  #set text(size: 8.15pt, fill: rgb("#334155"))
  *A Closing Word.* From a quiet veranda in Kumbakonam to Great Court at Trinity College, from hospital beds in Putney back to Chetput in Madras, *Srinivasa Ramanujan (1887--1920)* lived only thirty-two years---yet left humanity a century of light. Behind the formulas stood a deeply human circle: Komalatammal and Janakiammal, who guarded his health and preserved his leather trunk of loose pages; Ramaswamy Aiyer, Seshu Aiyar, Ramachandra Rao, and Narayana Iyer, who believed in a penniless young clerk; Hardy, Littlewood, and MacMahon, who met boldness with rigor; Rogers, whose forgotten work Ramanujan honored without envy; and generations of mathematicians, engineers, and formal verification builders who carried his sparks into constructive proof, honest acoustics, and self-verifying silicon. May this Edition-2 biography honor his memory the way he would have cherished most---by inviting the next young dreamer to pick up chalk, test every step honestly, and listen closely for the music in numbers.
]
