# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Morpheus Multi-Lane Repository Content-Integrity Components.

Decomposes the 16 repository integrity gates into 4 fault-isolated component
lanes plus an independent first-principles mathematical pillar coherence module
so no single gate failure or unhandled exception acts as a single point of
failure:
  - provenance:   CI-1, CI-2, CI-9, CI-10
  - publication:  CI-3, CI-4, CI-5, CI-6, CI-12
  - formal:       CI-7, CI-14, CI-16
  - math_seams:   CI-8, CI-11 (+ M1-M5 math coherence), CI-13, CI-15
"""

from __future__ import annotations

from typing import Callable, Dict, List, Tuple

from .common import (
    CANONICAL_PAPERS,
    FROZEN_BASELINE_SHA256,
    FROZEN_UNUSED_BIB_WAIVERS,
    LEGACY_EDITORIAL_WAIVERS,
    PRUNE_DIRS,
    ROOT,
    find_files_pruned,
    git_tracked_files,
    iter_lean_files,
    sha256_bytes,
    sha256_file,
    strip_lean_comments,
    strip_tex_comments,
)
from .lane_formal import (
    LANE_GATES as FORMAL_GATES,
    gate_ci7_lean_static_trust,
    gate_ci14_end_to_end_formalization,
    gate_ci16_forbid_unsafe_code,
)
from .lane_math_seams import (
    LANE_GATES as MATH_SEAMS_GATES,
    _self_test_ci13_bottleneck_guards,
    check_workflow_bottleneck_guards,
    gate_ci8_governance_ledgers,
    gate_ci11_cross_paper_seam_parity,
    gate_ci13_workflow_release_sync,
    gate_ci15_correspondence_principle,
)
from .lane_provenance import (
    LANE_GATES as PROVENANCE_GATES,
    gate_ci1_manifests,
    gate_ci2_provenance,
    gate_ci9_code_data_separation,
    gate_ci10_frozen_baselines,
    sync_provenance_sha256,
)
from .lane_publication import (
    LANE_GATES as PUBLICATION_GATES,
    _check_pdf_float_into_references,
    _extract_pdf_page_lines_uncompressed,
    _self_test_ci4_png_dpi,
    _self_test_ci5_editorial,
    check_title_abstract_editorial,
    gate_ci3_arxiv_bundles,
    gate_ci4_binary_privacy,
    gate_ci5_latex_bibtex,
    gate_ci6_markdown_links,
    gate_ci12_universal_lexicon,
    inspect_png_bytes,
)
from .math_coherence import (
    check_manuscript_math_coherence,
    run_self_test as math_coherence_self_test,
    verify_math_pillar_coherence,
)

GateSpec = Tuple[str, str, Callable[[], Tuple[bool, str]]]

LANE_ORDER: Tuple[str, ...] = ("provenance", "publication", "formal", "math_seams")

LANES: Dict[str, List[GateSpec]] = {
    "provenance": PROVENANCE_GATES,
    "publication": PUBLICATION_GATES,
    "formal": FORMAL_GATES,
    "math_seams": MATH_SEAMS_GATES,
}

ALL_GATES_ORDERED: List[Tuple[str, str, str, Callable[[], Tuple[bool, str]]]] = [
    ("CI-1", "provenance", "Data Model MANIFEST.sha256", gate_ci1_manifests),
    ("CI-2", "provenance", "PROVENANCE.md SHA-256 inventory", gate_ci2_provenance),
    ("CI-3", "publication", "arXiv bundles 0/0 headers & parity", gate_ci3_arxiv_bundles),
    ("CI-4", "publication", "PNG CRC/300-DPI & PDF privacy", gate_ci4_binary_privacy),
    ("CI-5", "publication", "LaTeX/BibTeX cross-references", gate_ci5_latex_bibtex),
    ("CI-6", "publication", "Markdown relative link integrity", gate_ci6_markdown_links),
    ("CI-7", "formal", "Lean 4.36.0 static trust boundary", gate_ci7_lean_static_trust),
    ("CI-8", "math_seams", "Governance ledgers consistency", gate_ci8_governance_ledgers),
    ("CI-9", "provenance", "Code-vs-Data Model separation", gate_ci9_code_data_separation),
    ("CI-10", "provenance", "Frozen baseline SHA-256 locks", gate_ci10_frozen_baselines),
    ("CI-11", "math_seams", "Cross-paper mathematical seam & pillar coherence", gate_ci11_cross_paper_seam_parity),
    ("CI-12", "publication", "Universal Lexicon & readability alignment", gate_ci12_universal_lexicon),
    ("CI-13", "math_seams", "Workflow & release-asset synchronization", gate_ci13_workflow_release_sync),
    ("CI-14", "formal", "End-to-end formalization ledger & DAG", gate_ci14_end_to_end_formalization),
    ("CI-15", "math_seams", "End-to-end Correspondence Principle & error bounds", gate_ci15_correspondence_principle),
    ("CI-16", "formal", "Six-language Forbid-Unsafe-Code enforcement", gate_ci16_forbid_unsafe_code),
]

__all__ = [
    "ALL_GATES_ORDERED",
    "CANONICAL_PAPERS",
    "FROZEN_BASELINE_SHA256",
    "FROZEN_UNUSED_BIB_WAIVERS",
    "LANES",
    "LANE_ORDER",
    "LEGACY_EDITORIAL_WAIVERS",
    "PRUNE_DIRS",
    "ROOT",
    "_check_pdf_float_into_references",
    "_extract_pdf_page_lines_uncompressed",
    "_self_test_ci4_png_dpi",
    "_self_test_ci5_editorial",
    "_self_test_ci13_bottleneck_guards",
    "check_manuscript_math_coherence",
    "check_title_abstract_editorial",
    "check_workflow_bottleneck_guards",
    "find_files_pruned",
    "gate_ci1_manifests",
    "inspect_png_bytes",
    "gate_ci2_provenance",
    "gate_ci3_arxiv_bundles",
    "gate_ci4_binary_privacy",
    "gate_ci5_latex_bibtex",
    "gate_ci6_markdown_links",
    "gate_ci7_lean_static_trust",
    "gate_ci8_governance_ledgers",
    "gate_ci9_code_data_separation",
    "gate_ci10_frozen_baselines",
    "gate_ci11_cross_paper_seam_parity",
    "gate_ci12_universal_lexicon",
    "gate_ci13_workflow_release_sync",
    "gate_ci14_end_to_end_formalization",
    "gate_ci15_correspondence_principle",
    "gate_ci16_forbid_unsafe_code",
    "git_tracked_files",
    "iter_lean_files",
    "math_coherence_self_test",
    "sha256_bytes",
    "sha256_file",
    "strip_lean_comments",
    "strip_tex_comments",
    "sync_provenance_sha256",
    "verify_math_pillar_coherence",
]
