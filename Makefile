# Prime cadences: build the paper, the arXiv bundle, and run the audits.
PAPER   := prime-cadences
PY      ?= python3
LATEXMK ?= latexmk

.PHONY: all pdf arxiv audit figures morpheus morpheus-bench lattice zfc-fuzz audit-env verify-ci preflight bib-check doc-check hexagon-packet hexagon-diagnose paper-preflight clean distclean

all: pdf

pdf: paper/$(PAPER).pdf

paper/$(PAPER).pdf: paper/$(PAPER).tex paper/references.bib $(wildcard paper/figures/*.pdf)
	cd paper && $(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error $(PAPER).tex

# arXiv bundle: source, pre-built .bbl, figures (arXiv does not run BibTeX on .bib alone).
arxiv: pdf
	mkdir -p arxiv
	tar --owner=0 --group=0 --numeric-owner -czf arxiv/$(PAPER)-arxiv.tar.gz -C paper $(PAPER).tex $(PAPER).bbl references.bib figures
	@echo "wrote arxiv/$(PAPER)-arxiv.tar.gz"

# Independent Paper #01 audits (each prints PASS/FAIL lines and a total).
audit:
	cd code && $(PY) math_audit.py
	cd code/deep && $(PY) audit.py
	cd code/eisenstein2 && $(PY) audit.py
	cd code/geometry && $(PY) audit.py
	cd code/open_q && $(PY) open_audit.py
	cd code/xcheck && $(PY) audit_xcheck.py

# First-party Apache-2.0 Morpheus proof language (.mph) + external benchmarks + Lean 4.36.0 check.
morpheus:
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo test --release --manifest-path morpheus/Cargo.toml
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo run --release --manifest-path morpheus/Cargo.toml -- --self-test --zfc-red-blue-fuzz 256 --check-dir morpheus/proofs --benchmark-dir morpheus/benchmarks

# Standalone Morpheus-AutoProver-v0.3 external benchmark scorecard (112 proofs across 5 suites).
morpheus-bench:
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo run --release --manifest-path morpheus/Cargo.toml -- --benchmark-dir morpheus/benchmarks

# First-party Apache-2.0 Proof OS / CI Security Lattice + Cloud Env Hygiene + ELF64 floor check.
lattice:
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo test --release --manifest-path lattice/Cargo.toml
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo run --release --manifest-path lattice/Cargo.toml -- --self-test --benchmark --audit-env --attest-paper papers/horizon_synthesis/piece1_propulsion_hardware --audit-elf lattice/target/release/morpheus-ci-lattice

# Dedicated Fast ZFC Red/Blue Pure-Math Dual-Fuzz (Rust Ed. 2024 + Freestanding C++20 0-bit parity).
zfc-fuzz:
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo test --release --manifest-path tests/zfc_redblue_fuzz_rust/Cargo.toml
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo run --release --manifest-path tests/zfc_redblue_fuzz_rust/Cargo.toml -- --self-test --fuzz 256

# Cloud/Remote environment health, dynamic-loader ban, and PATH security audit.
audit-env:
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo run --release --manifest-path lattice/Cargo.toml -- --audit-env

# Compact one-command pre-PR preflight matching SKILLS.md section 5 plus BibTeX, ZFC fuzz, env hygiene, and doc-drift audits.
preflight:
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path lattice/Cargo.toml -- --audit-env
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/safety_rust/Cargo.toml --
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/safety_rust/Cargo.toml -- --legion-matrix
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/intake_bot_rust/Cargo.toml -- --audit-all
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/zfc_redblue_fuzz_rust/Cargo.toml -- --self-test --fuzz 256
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/bot_health_rust/Cargo.toml --
	$(PY) -W error tests/content_integrity_audit.py
	$(PY) -W error tests/bib_audit.py --self-test --check-all
	$(PY) -W error tests/doc_drift_audit.py --self-test

# Offline BibTeX structural/DOI/eprint/duplicate check. Usage: make bib-check [BIB=path/to/references.bib]
BIB ?=
bib-check:
	@if [ -n "$(BIB)" ]; then $(PY) -W error tests/bib_audit.py --self-test --file "$(BIB)"; else $(PY) -W error tests/bib_audit.py --self-test --check-all; fi

# Inline repo-path and headline-count drift check across canonical governance docs.
doc-check:
	$(PY) -W error tests/doc_drift_audit.py --self-test

# Print MathJax-ready Hexagon submission card or run multi-engine bundle diagnostics.
# Usage: make hexagon-packet SLUG=piece2   |   make hexagon-diagnose SLUG=meta
SLUG ?= piece2
hexagon-packet:
	$(PY) -W error tests/build_hexagon_bundles.py --hexagon-packet "$(SLUG)"

hexagon-diagnose:
	$(PY) -W error tests/build_hexagon_bundles.py --diagnose "$(SLUG)"

# Full zero-warning repo-wide 16-gate CI integrity & safety sweep.
verify-ci:
	$(PY) -W error tests/content_integrity_audit.py
	$(PY) -W error tests/unsafe_audit.py --self-test
	$(PY) -W error tests/bib_audit.py --self-test --check-all
	$(PY) -W error tests/doc_drift_audit.py --self-test
	$(PY) -W error tests/parser_fuzz_audit.py --self-test --measure --replay-check
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path lattice/Cargo.toml -- --self-test --audit-env
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/safety_rust/Cargo.toml -- --self-test
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/safety_rust/Cargo.toml -- --legion-matrix
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/pr_bot_rust/Cargo.toml -- --self-test
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/intake_bot_rust/Cargo.toml -- --self-test --audit-all
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/zfc_redblue_fuzz_rust/Cargo.toml -- --self-test --fuzz 256
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/bot_health_rust/Cargo.toml -- --self-test --measure
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/celestial_spectral_rust/Cargo.toml -- --ab-neural --audit-horizon
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" cargo run --release --manifest-path tests/spectral_wave_lum_rust/Cargo.toml -- --audit-hs1
	$(PY) -W error tests/new_paper_scaffold.py --self-test
	$(PY) -W error tests/tikz_pipeline.py --self-test
	$(PY) -W error tests/cve_watchdog.py --self-test
	$(PY) -W error tests/build_hexagon_bundles.py --self-test
	$(PY) -W error tests/zenodo_paper_publisher.py --self-test

# End-to-end pure-TikZ & dual 150/300 DPI QA for a paper workspace.
# Usage: make tikz-dpi-qa PAPER_DIR=papers/yang_mills_correspondence
tikz-dpi-qa:
	$(PY) -W error tests/tikz_pipeline.py --verify "$(PAPER_DIR)"
	$(PY) -W error tests/tikz_pipeline.py --dpi-qa "$(PAPER_DIR)" --pages 1-3

# Read-only pre-submission preflight for a paper workspace (Code Model only; zero Data Model mutation).
# Usage: make paper-preflight PAPER_DIR=papers/horizon_synthesis/piece1_propulsion_hardware
PAPER_DIR ?= papers/horizon_synthesis/piece1_propulsion_hardware
paper-preflight:
	$(PY) -W error tests/content_integrity_audit.py
	$(PY) -W error tests/unsafe_audit.py --self-test
	$(PY) -W error tests/bib_audit.py --self-test --check-all
	$(PY) -W error tests/doc_drift_audit.py --self-test
	$(PY) -W error tests/build_hexagon_bundles.py --self-test
	$(PY) -W error tests/palomar_audit.py --self-test
	$(PY) -W error tests/formalization_audit.py --self-test
	RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
	  cargo run --release --manifest-path lattice/Cargo.toml -- --attest-paper $(PAPER_DIR)

# Regenerate the vector figures in paper/figures/.
figures:
	cd code/figures && $(PY) figs.py && $(PY) figs_geometry.py

clean:
	cd paper && $(LATEXMK) -c $(PAPER).tex
	find code -name __pycache__ -prune -exec rm -rf {} +

distclean: clean
	cd paper && $(LATEXMK) -C $(PAPER).tex
	rm -rf arxiv
