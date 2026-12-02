# Morpheus Data Model (`data/`)

Immutable, schema-typed, SHA-256-checksummed research outputs (**CC BY 4.0**).

> **Non-conflation rule:** Executable code in `swiftpp/`, `lean/`, and `rust/` (MIT License) never reads files from `data/` as proof of verification; it recomputes from first principles and writes validated records here only via explicit CLI export flags.

## Verification

Check integrity of all Data Model artifacts against the manifest:

```bash
sha256sum -c data/MANIFEST.sha256
sha256sum -c data/lexicon/MANIFEST.sha256
sha256sum -c data/zenodo/MANIFEST.sha256
sha256sum -c data/formalization/MANIFEST.sha256
```

## Layout

- `calibrations/` — Rung-1 distributional calibration and RCT outputs conforming to [`CALIBRATIONS.md`](../CALIBRATIONS.md) (`schema_version: "1.0.0"`).
- `lexicon/` — Morpheus Standardized Universal Lexicon (`morpheus_universal_lexicon.json`, `60` three-tier ISO 704 concepts, `120` deprecated-alias traps, `6` scoped symbols, SHA-256 manifested) enforced by CI Gate `CI-12` ([`../LEXICON.md`](../LEXICON.md)).
- `zenodo/` — Two-Tier Zenodo/DataCite per-paper Preprint DOI registry (`paper_dois.json`, `schema_version: "1.0.0"`, `12/12` canonical AMS `LaTeX` papers linked via `isSupplementedBy` to repository archive DOI `10.5281/zenodo.24727553`, SHA-256 manifested) consumed by [`../tests/zenodo_paper_publisher.py`](../tests/zenodo_paper_publisher.py) and [`.github/workflows/zenodo-paper-dois.yml`](../.github/workflows/zenodo-paper-dois.yml).
- `formalization/` — End-to-End Statement-to-Proof Formalization Ledger (`statement_ledger.json`, `schema_version: "1.0.0"`, SHA-256 manifested) linking canonical AMS `LaTeX` theorems directly to zero-Mathlib Lean 4.36.0 oracles, [`../formalization/`](../formalization/) Mathlib4 `v4.36.0` companion proofs, multi-plane calibration JSONs, and cross-paper Dependency DAGs, enforced by CI Gate `CI-14` ([`../FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md)).
- `MANIFEST.sha256` — SHA-256 checksums for every immutable record in `data/`.
