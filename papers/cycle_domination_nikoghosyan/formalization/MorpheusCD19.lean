-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusCD19.SimpleGraph.Kelmans
public import MorpheusCD19.SimpleGraph.Join
public import MorpheusCD19.DualityAndKelmans
public import MorpheusCD19.ExtremalFamilies
public import MorpheusCD19.TelescopingRepairs
public import MorpheusCD19.FrontierHypotheses
public import MorpheusCD19.GraphBridges
public import MorpheusCD19.Edition8Realizability
public import MorpheusCD19.Edition8LiNingFamilies

/-!
# Morpheus Paper #19 — Mathlib4 `v4.36.0` Formalization Root (`MorpheusCD19`)

Aggregates the modular `SimpleGraph` and extremal-cycle-domination proof libraries
backing Paper #19 (*Duality, Kelmans Potential, and Extremal Bounds in Cycle
Domination and Path-Length Graph Theory*), extending the merged
`google-deepmind/formal-papers` PR `#38` discharge (`1109232f8451`) of
Nikoghosyan (2009) and Li & Ning (2021).
-/
