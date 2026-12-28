-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Tactic
public import MorpheusCD19.TelescopingRepairs
public import MorpheusCD19.FrontierHypotheses
public import MorpheusCD19.GraphBridges
public import MorpheusCD19.Edition8Realizability
public import MorpheusCD19.SimpleGraph.KelmansPathLift
public import MorpheusCD19.SimpleGraph.CycleMaskExtraction

/-!
# Tier-`V1` End-to-End Cycle Composition & `κ`-Extra-Attachment Boost (`SimpleGraph.CycleComposition`)

Composes `SimpleGraph.CycleMaskExtraction` with Theorems 10–13 and 16–19 to close the cyclic
extraction gap completely at Tier `V1` over arbitrary finite `SimpleGraph V` (eliminating all
`4` formerly `partial` theorems in Paper #19) and proves the new `κ`-Extra-Attachment Boost Lemma
backing the Edition-9 Open Problem 3 closures:

1. `k3_smith_end_to_end_graph_bound`:
   Direct Tier-`V1` proof of `4 * k ≤ c` for any `k`-connected `SimpleGraph V` (`k ≥ 2`),
   longest cycle `C : SimpleCycle G c`, and external isolated triangle `K_3 = {x, y, z}`.
2. `bondy_k4_end_to_end_graph_bound`:
   Direct Tier-`V1` proof of `5 * G.minDegree - 1 ≤ Fintype.card V` (`δ ≥ 6`) for any
   `SimpleGraph V` with longest cycle `C`, disjoint residual component `R` (`c_bar(R) ≤ 3`),
   and longest external path `P` (`t ≥ 4`), automatically reversing `P` at `t = 4` whenever
   Theorem 19 places the `≤ 1` residual-degree endpoint at `v_4`.
3. `jung_and_master_g_end_to_end_graph_bounds`:
   Direct Tier-`V1` proofs of the Jung shifted-hyperbola two-branch bound and Master-`g`
   `+4r + r_2` two-branch bound directly on `c = C.vertexFinset.card`.
4. `kappa_extra_attachment_boost`:
   Direct Tier-`V1` proof that for any connected external residual subgraph `H` containing a
   `t`-vertex path `P` (`t ≥ 2`), shared endpoint attachments `S_0 = N_C(v_1) ∩ N_C(v_t)`
   (`|S_0| ≥ 2`), and total component attachments `N_C(H)`:
   - `(t + 1) * |S_0| + 2 * |N_C(H) \ S_0| ≤ c`;
   - if `G` is `κ`-connected and `H` is isolated from `V \ (C ∪ H)`, then `κ ≤ |N_C(H)|` and
     `(t + 1) * |S_0| + 2 * (κ - |S_0|) ≤ c`.
-/

@[expose] public section

namespace MorpheusCD19

/-! ### Part 1: End-to-End Tier-`V1` Smith `K_3` Closure (`4 * k ≤ c`) -/

private lemma card_filter_tri_union {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) (x y z : V) :
    (C.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)).card =
      (C.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)).card +
      (C.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)).card +
      (C.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)).card +
      (C.filter (fun w =>
        (G.Adj x w ∧ G.Adj y w) ∨ (G.Adj x w ∧ G.Adj z w) ∨ (G.Adj y w ∧ G.Adj z w))).card := by
  let Sx := C.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)
  let Sy := C.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)
  let Sz := C.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)
  let Sm := C.filter (fun w =>
    (G.Adj x w ∧ G.Adj y w) ∨ (G.Adj x w ∧ G.Adj z w) ∨ (G.Adj y w ∧ G.Adj z w))
  have hunion : C.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w) =
      ((Sx ∪ Sy) ∪ Sz) ∪ Sm := by
    ext w
    simp only [Sx, Sy, Sz, Sm, Finset.mem_union, Finset.mem_filter]
    by_cases hx : G.Adj x w <;> by_cases hy : G.Adj y w <;> by_cases hz : G.Adj z w <;>
      simp [hx, hy, hz]
  have hd1 : Disjoint Sx Sy := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Sx, Sy, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  have hd2 : Disjoint (Sx ∪ Sy) Sz := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Sx, Sy, Sz, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h | h
    · exact h2.2.1 h.2.1
    · exact h2.2.2.1 h.2.2.1
  have hd3 : Disjoint ((Sx ∪ Sy) ∪ Sz) Sm := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [Sx, Sy, Sz, Sm, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with (h | h) | h <;> rcases h2.2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
      first | exact h.2.1 a | exact h.2.2.1 a | exact h.2.2.1 b | exact h.2.2.2 b
  rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]

/-- End-to-end Tier-`V1` Smith `K_3` bound directly on `SimpleGraph V` and `SimpleCycle G c`:
any `k`-connected `SimpleGraph V` (`k ≥ 2`) with a longest cycle `C` and an isolated external
triangle `K_3 = {x, y, z}` satisfying `2 * |N_C(K_3)| ≤ c` obeys `4 * k ≤ c`. -/
theorem k3_smith_end_to_end_graph_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (x y z : V) (k : ℕ) (hk2 : 2 ≤ k)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hexy : G.Adj x y) (hexz : G.Adj x z) (heyz : G.Adj y z)
    (hxC : x ∉ C.vertexFinset) (hyC : y ∉ C.vertexFinset) (hzC : z ∉ C.vertexFinset)
    (hiso : ∀ u : V, (u = x ∨ u = y ∨ u = z) → ∀ v : V, G.Adj u v →
      v = x ∨ v = y ∨ v = z ∨ v ∈ C.vertexFinset)
    (hsep : 2 * (C.vertexFinset.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)).card ≤ c)
    (hconn : ∀ S : Finset V, S.card < k → (G.induce {w : V | w ∉ S}).Connected) :
    4 * k ≤ c := by
  have hC_card : C.vertexFinset.card = c := C.card_vertexFinset
  have hC_ne : C.vertexFinset.Nonempty := Finset.card_pos.mp (by have := C.hc3; omega)
  have hsep' : 2 * (C.vertexFinset.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)).card ≤
      C.vertexFinset.card := by rw [hC_card]; exact hsep
  have hk3 := k3_two_vertex_cut_connectivity_lemma G C.vertexFinset x y z k hC_ne
    hxC hyC hzC hxy hxz hyz hiso hsep' hconn
  have hcons := cycleExtractMasks_conservation G C x y z
  set L := cycleExtractMasks G C x y z
  have htot : (C.vertexFinset.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)).card =
      (C.vertexFinset.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)).card +
      (C.vertexFinset.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)).card +
      (C.vertexFinset.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)).card +
      (C.vertexFinset.filter (fun w =>
        (G.Adj x w ∧ G.Adj y w) ∨ (G.Adj x w ∧ G.Adj z w) ∨ (G.Adj y w ∧ G.Adj z w))).card :=
    card_filter_tri_union G C.vertexFinset x y z
  have hlen_att : (cycleAttachIdx G C x y z).length = L.length := by
    dsimp only [L, cycleExtractMasks]; rw [List.length_map]
  have h2L : 2 ≤ L.length := by
    have hk_tot := hk3.2.1
    have hL_eq := hcons.2.2.2.1
    omega
  have h2att : 2 ≤ (cycleAttachIdx G C x y z).length := by omega
  have hextract : 2 * (cycleAttachIdx G C x y z).length + 2 * cyclicK3Cross L ≤ c :=
    longest_cycle_k3_extract_cross_le_c G C hmax x y z
      hxy hxz hyz hexy hexz heyz hxC hyC hzC h2att
  have hcond : 1 ≤ countMulti L ∨ 2 ≤ singleGroups L := by
    have hm_eq := hcons.2.2.2.2.1
    have hsg_eq := hcons.2.2.2.2.2
    have h2cuts := hk3.2.2.2.1
    by_cases hm0 : countMulti L = 0
    · right
      have h12 : 1 ≤ (C.vertexFinset.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)).card +
          (C.vertexFinset.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)).card := by omega
      have h13 : 1 ≤ (C.vertexFinset.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)).card +
          (C.vertexFinset.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)).card := by omega
      have h23 : 1 ≤ (C.vertexFinset.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)).card +
          (C.vertexFinset.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)).card := by omega
      rw [hsg_eq]
      split_ifs <;> omega
    · left; omega
  have hcross : countMulti L + singleGroups L ≤ cyclicK3Cross L := by
    cases hL : L with
    | nil => rw [hL] at h2L; simp at h2L
    | cons a r =>
      cases r with
      | nil => rw [hL] at h2L; simp at h2L
      | cons b tl =>
        rw [hL] at hcond
        exact cyclic_k3_cross_v2 a b tl hcond
  have h4k := hk3.2.2.2.2
  have hL_eq := hcons.2.2.2.1
  have hm_eq := hcons.2.2.2.2.1
  have hsg_eq := hcons.2.2.2.2.2
  omega

/-! ### Part 2: End-to-End Tier-`V1` Bondy `k = 4`, Jung, & Master-`g` Compositions -/

private lemma card_neighbor_inter_path_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) (hnd : P.Nodup) (v : V) (hv : v ∈ P) :
    (G.neighborFinset v ∩ P.toFinset).card ≤ P.length - 1 := by
  have hsub : G.neighborFinset v ∩ P.toFinset ⊆ P.toFinset.erase v := by
    intro w hw
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨hw.1.ne.symm, hw.2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv), List.toFinset_card_of_nodup hnd] at hle
  exact hle

/-- End-to-end Tier-`V1` Bondy `k = 4` closure directly on `SimpleGraph V` and `SimpleCycle G c`:
given a longest cycle `C`, disjoint residual component `R`, and a longest `t`-vertex path `P` in `R`
(`t ≥ 4`, `δ(G) ≥ 6`), proves `5 * G.minDegree - 1 ≤ Fintype.card V` directly on `G` by combining
Theorem 19 (at `t = 4`, reversing `P` if `v_4` is the `≤ 1`-residual endpoint), Theorem 16 (`-e/+e`
order bridge), `cycleExtractMasks_conservation`, `longest_cycle_path_extract_weight_le_c`, and
Theorem 10's 1-bit telescoping! -/
theorem bondy_k4_end_to_end_graph_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (R : Finset V) (hdisj : Disjoint C.vertexFinset R)
    (P : List V) (ht4 : 4 ≤ P.length) (hP_nd : P.Nodup) (hP_ch : IsAdjChain G P)
    (hP_sub : ∀ w ∈ P, w ∈ R) (hd6 : 6 ≤ G.minDegree)
    (hcov0 : ∀ w ∈ G.neighborFinset (P[0]'(by omega)), w ∈ C.vertexFinset ∨ w ∈ R)
    (hcovt : ∀ w ∈ G.neighborFinset (P[P.length - 1]'(by omega)), w ∈ C.vertexFinset ∨ w ∈ R)
    (ht4_case : P.length = 4 →
      (∀ (u : {w : V | w ∈ R}) (cyc : (G.induce {w : V | w ∈ R}).Walk u u),
        cyc.IsCycle → cyc.length ≤ 3) ∧
      G.neighborFinset (P[0]'(by omega)) ∩ R ⊆
        {P[1]'(by omega), P[2]'(by omega), P[3]'(by omega)} ∧
      G.neighborFinset (P[3]'(by omega)) ∩ R ⊆
        {P[0]'(by omega), P[1]'(by omega), P[2]'(by omega)})
    (ht5_case : 5 ≤ P.length →
      (G.neighborFinset (P[0]'(by omega)) ∩ R).card ≤ 2 ∧
      (G.neighborFinset (P[P.length - 1]'(by omega)) ∩ R).card ≤ 2 ∧
      (G.neighborFinset (P[1]'(by omega)) ∩ P.toFinset).card ≤ 3) :
    5 * G.minDegree - 1 ≤ Fintype.card V := by
  have hP_disj : ∀ w ∈ P, w ∉ C.vertexFinset := fun w hw hC =>
    Finset.disjoint_left.mp hdisj hC (hP_sub w hw)
  have hCP_disj : Disjoint C.vertexFinset P.toFinset := by
    rw [Finset.disjoint_left]
    intro w hC hP
    exact hP_disj w (List.mem_toFinset.mp hP) hC
  have hP_card : P.toFinset.card = P.length := List.toFinset_card_of_nodup hP_nd
  have hC_card : C.vertexFinset.card = c := C.card_vertexFinset
  by_cases hlen4 : P.length = 4
  · rcases ht4_case hlen4 with ⟨hno_c4, hmax1, hmax4⟩
    set v1 := P[0]'(by omega)
    set v2 := P[1]'(by omega)
    set v3 := P[2]'(by omega)
    set v4 := P[3]'(by omega)
    have hP_eq : P = [v1, v2, v3, v4] := by
      cases P with
      | nil => simp at hlen4
      | cons a l1 =>
        cases l1 with
        | nil => simp at hlen4
        | cons b l2 =>
          cases l2 with
          | nil => simp at hlen4
          | cons d l3 =>
            cases l3 with
            | nil => simp at hlen4
            | cons f l4 =>
              cases l4 with
              | nil => rfl
              | cons _ _ => simp at hlen4
    have hne : v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
      rw [hP_eq] at hP_nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hP_nd
      exact ⟨hP_nd.1.1, hP_nd.1.2.1, hP_nd.1.2.2, hP_nd.2.1.1, hP_nd.2.1.2, hP_nd.2.2.1⟩
    have hadj : G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 := by
      rw [hP_eq] at hP_ch; exact ⟨hP_ch.1, hP_ch.2.1, hP_ch.2.2.1⟩
    have hmemR : v1 ∈ R ∧ v2 ∈ R ∧ v3 ∈ R ∧ v4 ∈ R :=
      ⟨hP_sub _ (List.getElem_mem _), hP_sub _ (List.getElem_mem _),
       hP_sub _ (List.getElem_mem _), hP_sub _ (List.getElem_mem _)⟩
    have hcov4' : ∀ w ∈ G.neighborFinset v4, w ∈ C.vertexFinset ∨ w ∈ R := by
      have hidx : P[P.length - 1]'(by omega) = v4 := by simp [v4, hlen4]
      exact hidx ▸ hcovt
    have hthm19 := four_vertex_longest_path_no_c4_endpoint_deg G C.vertexFinset R v1 v2 v3 v4
      hdisj hmemR.1 hmemR.2.1 hmemR.2.2.1 hmemR.2.2.2
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
      hadj.1 hadj.2.1 hadj.2.2 hno_c4 hmax1 hmax4 hcov0 hcov4'
    have hrun4 : ∀ (Q : List V) (hQ4 : Q.length = 4), Q.Nodup → IsAdjChain G Q →
        (∀ w ∈ Q, w ∉ C.vertexFinset) →
        G.minDegree - 1 ≤ (G.neighborFinset (Q[0]'(by omega)) ∩ C.vertexFinset).card →
        G.minDegree - 2 ≤ (G.neighborFinset (Q[3]'(by omega)) ∩ C.vertexFinset).card →
        5 * G.minDegree - 1 ≤ Fintype.card V := by
      intro Q hQ4 hQ_nd hQ_ch hQ_disj hQ0 hQ3
      have hQ_card : Q.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup hQ_nd, hQ4]
      have hCQ_disj : Disjoint C.vertexFinset Q.toFinset := by
        rw [Finset.disjoint_left]; intro w hC hQ; exact hQ_disj w (List.mem_toFinset.mp hQ) hC
      have hNP_q1 : (G.neighborFinset (Q[1]'(by omega)) ∩ Q.toFinset).card ≤ 3 := by
        have := card_neighbor_inter_path_le_sub_one G Q hQ_nd (Q[1]'(by omega)) (List.getElem_mem _)
        omega
      have hbr := graph_v2_external_degree_and_order_bridge G C.vertexFinset Q.toFinset
        (Q[1]'(by omega)) 4 hCQ_disj (by omega) (by omega) hNP_q1
      set e := (G.neighborFinset (Q[1]'(by omega)) \ (C.vertexFinset ∪ Q.toFinset)).card
      have hcons := cycleExtractMasks_conservation G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))
      set L := cycleExtractMasks G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))
      have hQ3_eq : Q[Q.length - 1]'(by omega) = Q[3]'(by omega) := by simp [hQ4]
      have hb0 : G.minDegree - 1 ≤ sumB0 L := by rw [hcons.1]; exact hQ0
      have hb2 : G.minDegree - 2 ≤ sumB2 L := by rw [hcons.2.2.1, hQ3_eq]; exact hQ3
      have hb1 : G.minDegree - 3 ≤ sumB1 L + e := by
        have := hbr.1; rw [hcons.2.1]; omega
      have h2L : 2 ≤ L.length := by
        have hle := List.countP_le_length (p := maskB0) (l := L)
        dsimp only [sumB0] at hb0; omega
      have h2att : 2 ≤ (cycleAttachIdx G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))).length := by
        have : L.length = (cycleAttachIdx G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))).length :=
          List.length_map _
        omega
      have hextract : cyclicWeight 4 L ≤ c := by
        have h := longest_cycle_path_extract_weight_le_c G C hmax Q (by omega) hQ_nd hQ_ch hQ_disj h2att
        simpa only [L, hQ4] using h
      have hbondy : 5 * G.minDegree - 1 ≤ cyclicWeight 4 L + (4 + e) := by
        cases hL : L with
        | nil => rw [hL] at h2L; simp at h2L
        | cons a r =>
          cases r with
          | nil => rw [hL] at h2L; simp at h2L
          | cons b tl =>
            rw [hL] at hb0 hb1 hb2
            exact (bondy_v2_charging_and_k4_dirac_annihilation.2.2.1 a b tl G.minDegree e hd6 hb0 hb2 hb1).2.1
      have hord := hbr.2.1
      rw [hC_card] at hord
      omega
    rcases hthm19.2.2.2.2 with ⟨h1, h4⟩ | ⟨h4, h1⟩
    · exact hrun4 P hlen4 hP_nd hP_ch hP_disj h1 h4
    · have hrev_len : P.reverse.length = 4 := by rw [List.length_reverse, hlen4]
      have hrev0 : P.reverse[0]'(by omega) = v4 := by
        rw [List.getElem_reverse]; simp [v4, hlen4]
      have hrev3 : P.reverse[3]'(by omega) = v1 := by
        rw [List.getElem_reverse]; simp [v1, hlen4]
      exact hrun4 P.reverse hrev_len (List.nodup_reverse.mpr hP_nd) (isAdjChain_reverse G P hP_ch)
        (fun w hw => hP_disj w (List.mem_reverse.mp hw)) (hrev0 ▸ h4) (hrev3 ▸ h1)
  · have ht5 : 5 ≤ P.length := by omega
    rcases ht5_case ht5 with ⟨hR0, hRt, hNP2⟩
    have hdeg_C : ∀ v : V, (∀ w ∈ G.neighborFinset v, w ∈ C.vertexFinset ∨ w ∈ R) →
        (G.neighborFinset v ∩ R).card ≤ 2 →
        G.minDegree - 2 ≤ (G.neighborFinset v ∩ C.vertexFinset).card := by
      intro v hcov hRv
      have hmin : G.minDegree ≤ (G.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree v
      have hun : G.neighborFinset v = (G.neighborFinset v ∩ C.vertexFinset) ∪ (G.neighborFinset v ∩ R) := by
        ext w; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hw; rcases hcov w hw with hC | hR
          · exact Or.inl ⟨hw, hC⟩
          · exact Or.inr ⟨hw, hR⟩
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hd : Disjoint (G.neighborFinset v ∩ C.vertexFinset) (G.neighborFinset v ∩ R) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
      rw [hun, Finset.card_union_of_disjoint hd] at hmin
      omega
    have hC0 := hdeg_C _ hcov0 hR0
    have hCt := hdeg_C _ hcovt hRt
    have hbr := graph_v2_external_degree_and_order_bridge G C.vertexFinset P.toFinset
      (P[1]'(by omega)) 4 hCP_disj (by omega) (by omega) hNP2
    set e := (G.neighborFinset (P[1]'(by omega)) \ (C.vertexFinset ∪ P.toFinset)).card
    -- Exact `c + P.length + e ≤ |V|` because `C`, `P`, and `N(v_2) \ (C ∪ P)` are pairwise disjoint:
    have hord_t : c + P.length + e ≤ Fintype.card V := by
      have hd_ext : Disjoint (C.vertexFinset ∪ P.toFinset)
          (G.neighborFinset (P[1]'(by omega)) \ (C.vertexFinset ∪ P.toFinset)) :=
        Finset.disjoint_sdiff
      have hle := Finset.card_le_univ
        ((C.vertexFinset ∪ P.toFinset) ∪
          (G.neighborFinset (P[1]'(by omega)) \ (C.vertexFinset ∪ P.toFinset)))
      rw [Finset.card_union_of_disjoint hd_ext, Finset.card_union_of_disjoint hCP_disj,
        hC_card, hP_card] at hle
      exact hle
    have hcons := cycleExtractMasks_conservation G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
    set L := cycleExtractMasks G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
    have hb0 : G.minDegree - 2 ≤ sumB0 L := by rw [hcons.1]; exact hC0
    have hb2 : G.minDegree - 2 ≤ sumB2 L := by rw [hcons.2.2.1]; exact hCt
    have hb1 : G.minDegree - 3 ≤ sumB1 L + e := by
      have := hbr.1; rw [hcons.2.1]; omega
    have h2L : 2 ≤ L.length := by
      have hle := List.countP_le_length (p := maskB0) (l := L)
      dsimp only [sumB0] at hb0; omega
    have h2att : 2 ≤ (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length := by
      have : L.length = (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length :=
        List.length_map _
      omega
    have hextract : cyclicWeight P.length L ≤ c :=
      longest_cycle_path_extract_weight_le_c G C hmax P ht4 hP_nd hP_ch hP_disj h2att
    have hbondy : 5 * G.minDegree - 1 ≤ cyclicWeight P.length L + (P.length + e) := by
      cases hL : L with
      | nil => rw [hL] at h2L; simp at h2L
      | cons a r =>
        cases r with
        | nil => rw [hL] at h2L; simp at h2L
        | cons b tl =>
          rw [hL] at hb0 hb1 hb2
          exact (bondy_v2_charging_and_k4_dirac_annihilation.2.2.2.1 a b tl P.length G.minDegree e ht5 hd6 hb0 hb2 hb1).2
    omega

/-- End-to-end Tier-`V1` Jung and Master-`g` two-branch bounds directly on `SimpleGraph V` and
`SimpleCycle G c` (discharging the formerly `partial` extraction gap of Theorems 11 and 12). -/
theorem jung_and_master_g_end_to_end_graph_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (P : List V) (ht4 : 4 ≤ P.length) (hP_nd : P.Nodup) (hP_ch : IsAdjChain G P)
    (hP_disj : ∀ w ∈ P, w ∉ C.vertexFinset) :
    (∀ k q e : ℕ, 5 ≤ k → k - 1 ≤ P.length →
      q + 3 ≤ (G.neighborFinset (P[0]'(by omega)) ∩ C.vertexFinset).card →
      q + 3 ≤ (G.neighborFinset (P[P.length - 1]'(by omega)) ∩ C.vertexFinset).card →
      q + 2 ≤ (G.neighborFinset (P[1]'(by omega)) ∩ C.vertexFinset).card + e →
      k * (q + 2) + k ≤ c ∨ 5 * q + 2 * k + 8 ≤ c + e) ∧
    (∀ lam g q r r2 e : ℕ, 5 ≤ lam → 2 ≤ g → g ≤ lam - 1 → lam - 1 ≤ P.length →
      lam + q + 1 - g + r ≤ (G.neighborFinset (P[0]'(by omega)) ∩ C.vertexFinset).card →
      lam + q + 1 - g + r ≤ (G.neighborFinset (P[P.length - 1]'(by omega)) ∩ C.vertexFinset).card →
      lam + q - g + r2 ≤ (G.neighborFinset (P[1]'(by omega)) ∩ C.vertexFinset).card + e →
      lam * (q + 2) + lam * (lam - g - 1 + r) ≤ c ∨
      7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 ≤ c + e) := by
  have hcons := cycleExtractMasks_conservation G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
  set L := cycleExtractMasks G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
  have hlen_att : L.length = (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length :=
    List.length_map _
  constructor
  · intro k q e hk hkt h0 ht h1
    have hb0 : q + 3 ≤ sumB0 L := by rw [hcons.1]; exact h0
    have hb2 : q + 3 ≤ sumB2 L := by rw [hcons.2.2.1]; exact ht
    have hb1 : q + 2 ≤ sumB1 L + e := by rw [hcons.2.1]; exact h1
    have h2L : 2 ≤ L.length := by
      have hle := List.countP_le_length (p := maskB0) (l := L); dsimp only [sumB0] at hb0; omega
    have hextract : cyclicWeight P.length L ≤ c :=
      longest_cycle_path_extract_weight_le_c G C hmax P ht4 hP_nd hP_ch hP_disj (by omega)
    have hjung : k * (q + 2) + k ≤ cyclicWeight P.length L ∨
        5 * q + 2 * k + 8 ≤ cyclicWeight P.length L + e := by
      cases hL : L with
      | nil => rw [hL] at h2L; simp at h2L
      | cons a r =>
        cases r with
        | nil => rw [hL] at h2L; simp at h2L
        | cons b tl =>
          rw [hL] at hb0 hb1 hb2
          exact jung_shifted_hyperbola_and_minimal_barriers.1 a b tl k P.length q e hk hkt hb0 hb2 hb1
    rcases hjung with hA | hB
    · exact Or.inl (le_trans hA hextract)
    · exact Or.inr (by omega)
  · intro lam g q r r2 e hlam hg2 hg_lt hlt h0 ht h1
    have hb0 : lam + q + 1 - g + r ≤ sumB0 L := by rw [hcons.1]; exact h0
    have hb2 : lam + q + 1 - g + r ≤ sumB2 L := by rw [hcons.2.2.1]; exact ht
    have hb1 : lam + q - g + r2 ≤ sumB1 L + e := by rw [hcons.2.1]; exact h1
    have h2L : 2 ≤ L.length := by
      have hle := List.countP_le_length (p := maskB0) (l := L); dsimp only [sumB0] at hb0; omega
    have hextract : cyclicWeight P.length L ≤ c :=
      longest_cycle_path_extract_weight_le_c G C hmax P ht4 hP_nd hP_ch hP_disj (by omega)
    have hmg : lam * (q + 2) + lam * (lam - g - 1 + r) ≤ cyclicWeight P.length L ∨
        7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 ≤ cyclicWeight P.length L + e := by
      cases hL : L with
      | nil => rw [hL] at h2L; simp at h2L
      | cons a r' =>
        cases r' with
        | nil => rw [hL] at h2L; simp at h2L
        | cons b tl =>
          rw [hL] at hb0 hb1 hb2
          exact shifted_master_g_hyperbola_and_lam5_wall.2.2.1 a b tl lam g P.length q r r2 e
            hlam hg2 hg_lt hlt hb0 hb2 hb1
    rcases hmg with hA | hB
    · exact Or.inl (le_trans hA hextract)
    · exact Or.inr (by omega)

/-! ### Part 3: NEW Universal Tier-`V1` `κ`-Extra-Attachment Boost Lemma (Lemma 5.4) -/

/-- Truncate a vertex list at its first hit inside `P`. -/
private def takeUntilIn {V : Type*} [DecidableEq V] (P : List V) : List V → List V
  | [] => []
  | x :: xs => if x ∈ P then [x] else x :: takeUntilIn P xs

private lemma takeUntilIn_props {V : Type*} [DecidableEq V] (G : SimpleGraph V) (P : List V) :
    ∀ (L : List V), L.Nodup → IsAdjChain G L → (∃ z ∈ L, z ∈ P) →
      let Q := takeUntilIn P L
      ∃ hne : Q ≠ [],
        Q.Nodup ∧ IsAdjChain G Q ∧
        (∀ hL : L ≠ [], Q.head hne = L.head hL) ∧
        Q.getLast hne ∈ P ∧
        (∀ w ∈ Q, w ∈ L) ∧
        (∀ w ∈ Q.dropLast, w ∉ P)
  | [], _, _, ⟨_, hz, _⟩ => by simp at hz
  | x :: xs, hnd, hch, ⟨z, hz, hzP⟩ => by
    dsimp only [takeUntilIn]
    by_cases hxP : x ∈ P
    · rw [ite_eq_left hxP]
      refine ⟨by simp, List.nodup_singleton x, trivial, fun _ => rfl, by simpa using hxP,
        fun w hw => by simp at hw; subst hw; exact List.Mem.head _,
        fun w hw => by simp at hw⟩
    · rw [ite_eq_right hxP]
      have hmem_xs : ∃ z' ∈ xs, z' ∈ P := by
        rcases List.mem_cons.mp hz with rfl | hrest
        · exact absurd hzP hxP
        · exact ⟨z, hrest, hzP⟩
      have hxs_ne : xs ≠ [] := by rintro rfl; rcases hmem_xs with ⟨_, hm, _⟩; simp at hm
      have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
      have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hch_xs : IsAdjChain G xs := by
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons y ys => exact hch.2
      have hxhd : G.Adj x (xs.head hxs_ne) := by
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons y ys => exact hch.1
      rcases takeUntilIn_props G P xs hnd_xs hch_xs hmem_xs with
        ⟨hne, hq_nd, hq_ch, hq_hd, hq_last, hq_sub, hq_drop⟩
      refine ⟨by simp, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun hmx => hx_not_xs (hq_sub x hmx), hq_nd⟩
      · cases hq : takeUntilIn P xs with
        | nil => exact absurd hq hne
        | cons y ys =>
          have hy : y = xs.head hxs_ne := by
            have := hq_hd hxs_ne; simp [hq] at this; exact this
          rw [hq] at hq_ch
          exact ⟨hy ▸ hxhd, hq_ch⟩
      · simp only [List.getLast_cons hne]; exact hq_last
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.Mem.head _
        · exact List.Mem.tail _ (hq_sub w hw')
      · intro w hw
        rw [List.dropLast_cons_of_ne_nil hne] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hxP
        · exact hq_drop w hw'

private lemma isAdjChain_take {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V) (n : ℕ), IsAdjChain G L → IsAdjChain G (L.take n)
  | [], _, _ => by simp [IsAdjChain]
  | _, 0, _ => by simp [IsAdjChain]
  | [x], _ + 1, _ => by simp [IsAdjChain]
  | x :: y :: rest, n + 1, hch => by
    cases n with
    | zero => simp [IsAdjChain]
    | succ m => exact ⟨hch.1, isAdjChain_take G (y :: rest) (m + 1) hch.2⟩

private lemma isAdjChain_drop {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V) (n : ℕ), IsAdjChain G L → IsAdjChain G (L.drop n)
  | L, 0, hch => hch
  | [], _ + 1, _ => by simp [IsAdjChain]
  | [_], _ + 1, _ => by simp [IsAdjChain]
  | _ :: y :: rest, n + 1, hch => isAdjChain_drop G (y :: rest) n hch.2

private lemma isAdjChain_dropLast_append {V : Type*} (G : SimpleGraph V) :
    ∀ (Q R : List V) (hQ : Q ≠ []) (hR : R ≠ []),
      IsAdjChain G Q → IsAdjChain G R → Q.getLast hQ = R.head hR →
      IsAdjChain G (Q.dropLast ++ R)
  | [], _, hQ, _, _, _, _ => absurd rfl hQ
  | [x], R, _, hR, _, hR_ch, hEq => by
    simpa using hR_ch
  | x :: y :: rest, R, _, hR, hQ_ch, hR_ch, hEq => by
    have hyne : y :: rest ≠ [] := by simp
    have ih := isAdjChain_dropLast_append G (y :: rest) R hyne hR hQ_ch.2 hR_ch
      (by simpa [List.getLast_cons hyne] using hEq)
    rw [List.dropLast_cons_of_ne_nil hyne, List.cons_append]
    cases hdl : (y :: rest).dropLast with
    | nil =>
      -- `y :: rest` had length 1, so `rest = []` and `y = R.head hR`
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons z zs => simp [List.dropLast_cons_of_ne_nil] at hdl
      subst hrest_nil
      cases R with
      | nil => exact absurd rfl hR
      | cons r0 rs =>
        have hyr : y = r0 := by simpa using hEq
        exact ⟨hyr ▸ hQ_ch.1, hR_ch⟩
    | cons d ds =>
      have hdy : d = y := by
        cases rest with
        | nil => simp at hdl
        | cons z zs =>
          rw [List.dropLast_cons_of_ne_nil (by simp)] at hdl
          injection hdl with h1; exact h1.symm
      rw [hdl, List.cons_append] at ih
      exact ⟨hdy ▸ hQ_ch.1, ih⟩

/-- Half-path detour bound: if `C.vert i` attaches to BOTH endpoints of a `t`-vertex path `P` in a
connected external subgraph `H`, and `C.vert j` attaches to ANY vertex `h ∈ H` (`i ≠ j`), then
`P.length + 3 ≤ 2 * cyclicArcGap i j` (and symmetrically `P.length + 3 ≤ 2 * cyclicArcGap j i`). -/
private lemma half_path_detour_gap_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (H : Finset V) (hdisj : Disjoint C.vertexFinset H)
    (hH_conn : (G.induce {w : V | w ∈ H}).Connected)
    (P : List V) (ht2 : 2 ≤ P.length) (hP_nd : P.Nodup) (hP_ch : IsAdjChain G P)
    (hP_sub : ∀ w ∈ P, w ∈ H)
    (i j : Fin c) (hij : i ≠ j)
    (hi0 : G.Adj (P[0]'(by omega)) (C.vert i))
    (hit : G.Adj (P[P.length - 1]'(by omega)) (C.vert i))
    (h : V) (hhH : h ∈ H) (hjh : G.Adj h (C.vert j)) :
    P.length + 3 ≤ 2 * cyclicArcGap i j ∧ P.length + 3 ≤ 2 * cyclicArcGap j i := by
  have hH_disj : ∀ w ∈ H, w ∉ C.vertexFinset := fun w hw hC =>
    Finset.disjoint_left.mp hdisj hC hw
  have hv0H : P[0]'(by omega) ∈ H := hP_sub _ (List.getElem_mem _)
  rcases hH_conn.preconnected ⟨h, hhH⟩ ⟨P[0]'(by omega), hv0H⟩ with ⟨walkH⟩
  let pw := walkH.toPath
  let emb := SimpleGraph.Embedding.induce (G := G) {w : V | w ∈ H}
  let wG := pw.1.map emb.toHom
  have hwG_path : wG.IsPath := pw.2.map emb.injective
  have hwG_lp := walk_isPath_to_listPath wG hwG_path
  let L := wG.support
  have hL_ne : L ≠ [] := by cases wG <;> simp [L]
  have hL_nd : L.Nodup := hwG_lp.1.2.2.2
  have hL_ch : IsAdjChain G L := hwG_lp.1.2.2.1
  have hL_hd : L.head hL_ne = h := by
    have hh := hwG_lp.1.1
    rw [List.head?_eq_some_head hL_ne, Option.some.injEq] at hh; exact hh
  have hL_subH : ∀ w ∈ L, w ∈ H := by
    intro w hw
    dsimp only [L, wG] at hw
    rw [SimpleGraph.Walk.support_map] at hw
    rcases List.mem_map.mp hw with ⟨t, _, rfl⟩
    exact t.2
  have hL_hitP : ∃ z ∈ L, z ∈ P := by
    refine ⟨P[0]'(by omega), ?_, List.getElem_mem _⟩
    have hl : L.getLast hL_ne = P[0]'(by omega) := by
      have h0 := hwG_lp.1.2.1
      rw [List.getLast?_eq_some_getLast hL_ne, Option.some.injEq] at h0; exact h0
    exact hl ▸ List.getLast_mem hL_ne
  rcases takeUntilIn_props G P L hL_nd hL_ch hL_hitP with
    ⟨hQ_ne, hQ_nd, hQ_ch, hQ_hd, hQ_lastP, hQ_subL, hQ_drop⟩
  rcases List.mem_iff_getElem.mp hQ_lastP with ⟨r, hr_lt, hr_eq⟩
  -- Left detour `Q_L = Q.dropLast ++ (P.take (r + 1)).reverse` (from `h` to `P[0]`, length `≥ r + 1`):
  let PL := (P.take (r + 1)).reverse
  have hPL_len : PL.length = r + 1 := by simp [PL, Nat.min_eq_left (by omega : r + 1 ≤ P.length)]
  have hPL_ne : PL ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPL_hd : PL.head hPL_ne = P[r]'hr_lt := by
    dsimp only [PL]
    rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_take]
    congr 1; simp [Nat.min_eq_left (by omega : r + 1 ≤ P.length)]
  have hPL_last : PL.getLast hPL_ne = P[0]'(by omega) := by
    dsimp only [PL]
    rw [List.getLast_reverse, List.head_eq_getElem_zero, List.getElem_take]
  let QL := (takeUntilIn P L).dropLast ++ PL
  have hQL_ne : QL ≠ [] := by simp [QL, hPL_ne]
  have hQL_nd : QL.Nodup := by
    refine List.nodup_append.mpr ⟨hQ_nd.sublist (List.dropLast_sublist _),
      List.nodup_reverse.mpr (hP_nd.sublist (List.take_sublist _ _)), ?_⟩
    intro a ha b hb hab
    subst hab
    exact hQ_drop a ha (List.mem_of_mem_take (List.mem_reverse.mp hb))
  have hQL_ch : IsAdjChain G QL :=
    isAdjChain_dropLast_append G _ PL hQ_ne hPL_ne hQ_ch
      (isAdjChain_reverse G _ (isAdjChain_take G P (r + 1) hP_ch)) (by rw [hPL_hd, hr_eq])
  have hQL_disj : ∀ w ∈ QL, w ∉ C.vertexFinset := by
    intro w hw; rcases List.mem_append.mp hw with hw1 | hw2
    · exact hH_disj w (hL_subH w (hQ_subL w (List.dropLast_subset _ hw1)))
    · exact hH_disj w (hP_sub w (List.mem_of_mem_take (List.mem_reverse.mp hw2)))
  have hQL_hd : QL.head hQL_ne = h := by
    by_cases hdl : (takeUntilIn P L).dropLast = []
    · have hlen1 : (takeUntilIn P L).length = 1 := by
        have := congrArg List.length hdl; simp at this
        have := List.length_pos_of_ne_nil hQ_ne; omega
      have hheq : (takeUntilIn P L).head hQ_ne = (takeUntilIn P L).getLast hQ_ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      simp only [QL, hdl, List.nil_append, hPL_hd, hr_eq, ← hheq, hQ_hd hL_ne, hL_hd]
    · rw [List.head_append_of_ne_nil hdl, List.head_dropLast, hQ_hd hL_ne, hL_hd]
  have hQL_last : QL.getLast hQL_ne = P[0]'(by omega) := by
    rw [List.getLast_append_of_ne_nil _ hPL_ne, hPL_last]
  have hQL_len : r + 1 ≤ QL.length := by dsimp only [QL]; rw [List.length_append, hPL_len]; omega
  -- Right detour `Q_R = Q.dropLast ++ P.drop r` (from `h` to `P[t-1]`, length `≥ P.length - r`):
  let PR := P.drop r
  have hPR_len : PR.length = P.length - r := by simp [PR]
  have hPR_ne : PR ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPR_hd : PR.head hPR_ne = P[r]'hr_lt := by
    dsimp only [PR]; rw [List.head_eq_getElem_zero, List.getElem_drop]; simp
  have hPR_last : PR.getLast hPR_ne = P[P.length - 1]'(by omega) := by
    dsimp only [PR]; rw [List.getLast_eq_getElem, List.getElem_drop]
    congr 1; simp; omega
  let QR := (takeUntilIn P L).dropLast ++ PR
  have hQR_ne : QR ≠ [] := by simp [QR, hPR_ne]
  have hQR_nd : QR.Nodup := by
    refine List.nodup_append.mpr ⟨hQ_nd.sublist (List.dropLast_sublist _),
      hP_nd.sublist (List.drop_sublist _ _), ?_⟩
    intro a ha b hb hab
    subst hab
    exact hQ_drop a ha (List.mem_of_mem_drop hb)
  have hQR_ch : IsAdjChain G QR :=
    isAdjChain_dropLast_append G _ PR hQ_ne hPR_ne hQ_ch (isAdjChain_drop G P r hP_ch)
      (by rw [hPR_hd, hr_eq])
  have hQR_disj : ∀ w ∈ QR, w ∉ C.vertexFinset := by
    intro w hw; rcases List.mem_append.mp hw with hw1 | hw2
    · exact hH_disj w (hL_subH w (hQ_subL w (List.dropLast_subset _ hw1)))
    · exact hH_disj w (hP_sub w (List.mem_of_mem_drop hw2))
  have hQR_hd : QR.head hQR_ne = h := by
    by_cases hdl : (takeUntilIn P L).dropLast = []
    · have hlen1 : (takeUntilIn P L).length = 1 := by
        have := congrArg List.length hdl; simp at this
        have := List.length_pos_of_ne_nil hQ_ne; omega
      have hheq : (takeUntilIn P L).head hQ_ne = (takeUntilIn P L).getLast hQ_ne := by
        rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]; congr 1; omega
      simp only [QR, hdl, List.nil_append, hPR_hd, hr_eq, ← hheq, hQ_hd hL_ne, hL_hd]
    · rw [List.head_append_of_ne_nil hdl, List.head_dropLast, hQ_hd hL_ne, hL_hd]
  have hQR_last : QR.getLast hQR_ne = P[P.length - 1]'(by omega) := by
    rw [List.getLast_append_of_ne_nil _ hPR_ne, hPR_last]
  have hQR_len : P.length - r ≤ QR.length := by dsimp only [QR]; rw [List.length_append, hPR_len]; omega
  -- Apply `longest_cycle_detour_arc_bound` in both directions:
  have hg_ji_L := longest_cycle_detour_arc_bound G C hmax j i hij.symm QL hQL_ne hQL_nd hQL_ch hQL_disj
    (hQL_hd ▸ hjh.symm) (hQL_last ▸ hi0)
  have hg_ji_R := longest_cycle_detour_arc_bound G C hmax j i hij.symm QR hQR_ne hQR_nd hQR_ch hQR_disj
    (hQR_hd ▸ hjh.symm) (hQR_last ▸ hit)
  have hg_ij_L := longest_cycle_detour_arc_bound G C hmax i j hij QL.reverse (by simp [hQL_ne])
    (List.nodup_reverse.mpr hQL_nd) (isAdjChain_reverse G QL hQL_ch)
    (fun w hw => hQL_disj w (List.mem_reverse.mp hw))
    (by rw [List.head_reverse, hQL_last]; exact hi0.symm)
    (by rw [List.getLast_reverse, hQL_hd]; exact hjh)
  have hg_ij_R := longest_cycle_detour_arc_bound G C hmax i j hij QR.reverse (by simp [hQR_ne])
    (List.nodup_reverse.mpr hQR_nd) (isAdjChain_reverse G QR hQR_ch)
    (fun w hw => hQR_disj w (List.mem_reverse.mp hw))
    (by rw [List.head_reverse, hQR_last]; exact hit.symm)
    (by rw [List.getLast_reverse, hQR_hd]; exact hjh)
  rw [List.length_reverse] at hg_ij_L hg_ij_R
  omega

/-- Extra attachments of `NH \ S_0` strictly inside the clockwise arc `(x, y)` in clockwise order. -/
private def arcExtras {c : ℕ} (x y : Fin c) (idxExtra : List (Fin c)) : List (Fin c) :=
  if x.val < y.val then
    idxExtra.filter (fun k => decide (x.val < k.val ∧ k.val < y.val))
  else
    idxExtra.filter (fun k => decide (x.val < k.val)) ++
    idxExtra.filter (fun k => decide (k.val < y.val))

private lemma cyclicArcGap_add_strict {c : ℕ} (x a b : Fin c)
    (h1 : 0 < cyclicArcGap x a) (h2 : cyclicArcGap x a < cyclicArcGap x b) :
    cyclicArcGap x a + cyclicArcGap a b = cyclicArcGap x b := by
  dsimp only [cyclicArcGap] at h1 h2 ⊢
  have hx := x.isLt; have ha := a.isLt; have hb := b.isLt
  by_cases hxa : x.val < a.val <;> by_cases hxb : x.val < b.val <;> by_cases hab : a.val < b.val <;>
    simp [hxa, hxb, hab] at h1 h2 ⊢ <;> omega

private lemma loaded_arc_gap_boost {c : ℕ} (t : ℕ) (x y : Fin c) (ws : List (Fin c))
    (_hxy : x ≠ y)
    (hdir : t + 1 ≤ cyclicArcGap x y)
    (hinc : ws.Pairwise (fun a b => cyclicArcGap x a < cyclicArcGap x b))
    (hin : ∀ w ∈ ws, 0 < cyclicArcGap x w ∧ cyclicArcGap x w < cyclicArcGap x y)
    (hstart : ∀ w ∈ ws, t + 3 ≤ 2 * cyclicArcGap x w)
    (hend : ∀ w ∈ ws, t + 3 ≤ 2 * cyclicArcGap w y)
    (hstep : ∀ a b : Fin c, a ∈ ws → b ∈ ws → a ≠ b → 2 ≤ cyclicArcGap a b) :
    t + 1 + 2 * ws.length ≤ cyclicArcGap x y := by
  cases ws with
  | nil => simpa using hdir
  | cons w0 rest =>
    have haux : ∀ (u : Fin c) (ys : List (Fin c)),
        (u :: ys).Pairwise (fun a b => cyclicArcGap x a < cyclicArcGap x b) →
        (∀ w ∈ u :: ys, 0 < cyclicArcGap x w ∧ cyclicArcGap x w < cyclicArcGap x y) →
        (∀ w ∈ u :: ys, t + 3 ≤ 2 * cyclicArcGap w y) →
        (∀ a b : Fin c, a ∈ u :: ys → b ∈ u :: ys → a ≠ b → 2 ≤ cyclicArcGap a b) →
        t + 3 + 4 * ys.length ≤ 2 * cyclicArcGap u y := by
      intro u ys
      induction ys generalizing u with
      | nil =>
        intro _ _ he _; simpa using he u (List.Mem.head _)
      | cons v vs ih =>
        intro hp hi he hs
        have hpc := List.pairwise_cons.mp hp
        have huv_lt : cyclicArcGap x u < cyclicArcGap x v := hpc.1 v (List.Mem.head _)
        have hu_pos : 0 < cyclicArcGap x u := (hi u (List.Mem.head _)).1
        have hv_lt : cyclicArcGap x v < cyclicArcGap x y := (hi v (List.Mem.tail _ (List.Mem.head _))).2
        have huv_ne : u ≠ v := by intro h; subst h; omega
        have hadd1 := cyclicArcGap_add_strict x u v hu_pos huv_lt
        have hadd2 := cyclicArcGap_add_strict x u y hu_pos (by omega)
        have hadd3 := cyclicArcGap_add_strict x v y (by omega) hv_lt
        have hgap_split : cyclicArcGap u y = cyclicArcGap u v + cyclicArcGap v y := by omega
        have huv2 := hs u v (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) huv_ne
        have hrec := ih v hpc.2
          (fun w hw => hi w (List.Mem.tail _ hw))
          (fun w hw => he w (List.Mem.tail _ hw))
          (fun a b ha hb => hs a b (List.Mem.tail _ ha) (List.Mem.tail _ hb))
        simp only [List.length_cons] at hrec ⊢
        omega
    have htail := haux w0 rest hinc hin hend hstep
    have hw0_in := hin w0 (List.Mem.head _)
    have hadd := cyclicArcGap_add_strict x w0 y hw0_in.1 hw0_in.2
    have hst := hstart w0 (List.Mem.head _)
    simp only [List.length_cons]
    omega

/-- **NEW Lemma 5.4 (Universal Tier-`V1` `κ`-Extra-Attachment Boost):**
For any finite `SimpleGraph V`, longest cycle `C : SimpleCycle G c`, connected external residual
subgraph `H` disjoint from `C.vertexFinset` containing a `t`-vertex simple path `P` (`t ≥ 2`),
shared endpoint attachments `S_0 = N_C(v_1) ∩ N_C(v_t)` with `2 ≤ |S_0|`, and full component
attachments `N_C(H)`:
1. `(t + 1) * |S_0| + 2 * |N_C(H) \ S_0| ≤ c`;
2. Every extra attachment in `N_C(H) \ S_0` boosts the arc sum by `+2` (even when multiple extra
   attachments fall inside the same `S_0`-arc), and if `G` is `κ`-connected with `H` isolated
   from `V \ (C ∪ H)`, then `κ ≤ |N_C(H)|` and `(t + 1) * |S_0| + 2 * (κ - |S_0|) ≤ c`. -/
theorem kappa_extra_attachment_boost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (H : Finset V) (hdisj : Disjoint C.vertexFinset H)
    (hH_conn : (G.induce {w : V | w ∈ H}).Connected)
    (P : List V) (ht2 : 2 ≤ P.length) (hP_nd : P.Nodup) (hP_ch : IsAdjChain G P)
    (hP_sub : ∀ w ∈ P, w ∈ H)
    (hS0_ge2 : 2 ≤ (C.vertexFinset.filter (fun w =>
      G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card) :
    let S0 := C.vertexFinset.filter (fun w =>
      G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)
    let NH := C.vertexFinset.filter (fun w => ∃ h ∈ H, G.Adj h w)
    (P.length + 1) * S0.card + 2 * (NH \ S0).card ≤ c ∧
    (∀ κ : ℕ,
      (∀ h ∈ H, ∀ w : V, G.Adj h w → w ∈ H ∨ w ∈ C.vertexFinset) →
      (∀ S : Finset V, S.card < κ → (G.induce {w : V | w ∉ S}).Connected) →
      κ ≤ NH.card ∧ (P.length + 1) * S0.card + 2 * (κ - S0.card) ≤ c) := by
  set v0 := P[0]'(by omega)
  set vt := P[P.length - 1]'(by omega)
  set S0 := C.vertexFinset.filter (fun w => G.Adj v0 w ∧ G.Adj vt w)
  set NH := C.vertexFinset.filter (fun w => ∃ h ∈ H, G.Adj h w)
  have hS0_sub_NH : S0 ⊆ NH := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, v0, hP_sub _ (List.getElem_mem _), hw.2.1⟩
  let idxS0 := (List.finRange c).filter (fun i => decide (C.vert i ∈ S0))
  let idxExtra := (List.finRange c).filter (fun i => decide (C.vert i ∈ NH \ S0))
  have hS0_len : idxS0.length = S0.card := by
    have h1 : idxS0.length = (List.finRange c).countP (fun i => decide (C.vert i ∈ S0)) :=
      (List.countP_eq_length_filter).symm
    rw [h1, countP_finRange_eq_card_filter_image C.vert C.inj (fun w => w ∈ S0)]
    congr 1; ext w; simp [S0, SimpleCycle.vertexFinset]
  have hEx_len : idxExtra.length = (NH \ S0).card := by
    have h1 : idxExtra.length = (List.finRange c).countP (fun i => decide (C.vert i ∈ NH \ S0)) :=
      (List.countP_eq_length_filter).symm
    rw [h1, countP_finRange_eq_card_filter_image C.vert C.inj (fun w => w ∈ NH \ S0)]
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_sdiff, NH, SimpleCycle.vertexFinset]
    tauto
  have hpwS0 : idxS0.Pairwise (fun a b : Fin c => a.val < b.val) :=
    (List.pairwise_lt_finRange c).filter _
  have hpwEx : idxExtra.Pairwise (fun a b : Fin c => a.val < b.val) :=
    (List.pairwise_lt_finRange c).filter _
  have hndS0 : idxS0.Nodup := (List.nodup_finRange c).filter _
  have hndEx : idxExtra.Nodup := (List.nodup_finRange c).filter _
  have h2S0 : 2 ≤ idxS0.length := by omega
  have hsum_c : ((cyclicPairs idxS0).map (fun p => cyclicArcGap p.1 p.2)).sum = c :=
    cyclicArcGap_sum_eq idxS0 hpwS0 h2S0
  -- Pairwise detour gap ≥ 2 between any two distinct attachments of `NH`:
  have hNH_step2 : ∀ a b : Fin c, C.vert a ∈ NH → C.vert b ∈ NH → a ≠ b →
      2 ≤ cyclicArcGap a b := by
    intro a b ha hb hab
    rcases (Finset.mem_filter.mp ha).2 with ⟨haH, hha, hadjA⟩
    rcases (Finset.mem_filter.mp hb).2 with ⟨hbH, hhb, hadjB⟩
    rcases hH_conn.preconnected ⟨haH, hha⟩ ⟨hbH, hhb⟩ with ⟨walkH⟩
    let pw := walkH.toPath
    let emb := SimpleGraph.Embedding.induce (G := G) {w : V | w ∈ H}
    let wG := pw.1.map emb.toHom
    have hwG_lp := walk_isPath_to_listPath wG (pw.2.map emb.injective)
    let Q := wG.support
    have hQ_ne : Q ≠ [] := by cases wG <;> simp [Q]
    have hQ_hd : Q.head hQ_ne = haH := by
      have hh := hwG_lp.1.1; rw [List.head?_eq_some_head hQ_ne, Option.some.injEq] at hh; exact hh
    have hQ_lt : Q.getLast hQ_ne = hbH := by
      have hl := hwG_lp.1.2.1; rw [List.getLast?_eq_some_getLast hQ_ne, Option.some.injEq] at hl; exact hl
    have hQ_disj : ∀ w ∈ Q, w ∉ C.vertexFinset := by
      intro w hw hC
      dsimp only [Q, wG] at hw; rw [SimpleGraph.Walk.support_map] at hw
      rcases List.mem_map.mp hw with ⟨t, _, rfl⟩
      exact Finset.disjoint_left.mp hdisj hC t.2
    have hdet := longest_cycle_detour_arc_bound G C hmax a b hab Q hQ_ne hwG_lp.1.2.2.2 hwG_lp.1.2.2.1
      hQ_disj (hQ_hd ▸ hadjA.symm) (hQ_lt ▸ hadjB)
    have hQ_pos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQ_ne
    omega
  -- Per-arc boost `(P.length + 1) + 2 * (arcExtras p.1 p.2 idxExtra).length ≤ cyclicArcGap p.1 p.2`:
  have harc_boost : ∀ p ∈ cyclicPairs idxS0,
      P.length + 1 + 2 * (arcExtras p.1 p.2 idxExtra).length ≤ cyclicArcGap p.1 p.2 := by
    intro p hp
    have hinfo := cyclicPairs_mem_info idxS0 hndS0 h2S0 p hp
    have hp1S0 : C.vert p.1 ∈ S0 := of_decide_eq_true (List.mem_filter.mp hinfo.2.1).2
    have hp2S0 : C.vert p.2 ∈ S0 := of_decide_eq_true (List.mem_filter.mp hinfo.2.2).2
    have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hP_disj : ∀ w ∈ P, w ∉ C.vertexFinset := fun w hw hC =>
      Finset.disjoint_left.mp hdisj hC (hP_sub w hw)
    have hdir : P.length + 1 ≤ cyclicArcGap p.1 p.2 :=
      longest_cycle_detour_arc_bound G C hmax p.1 p.2 hinfo.1 P hP_ne hP_nd hP_ch hP_disj
        (by rw [List.head_eq_getElem_zero]; exact (Finset.mem_filter.mp hp1S0).2.1.symm)
        (by rw [List.getLast_eq_getElem]; exact (Finset.mem_filter.mp hp2S0).2.2)
    have hmem_ex : ∀ w ∈ arcExtras p.1 p.2 idxExtra, w ∈ idxExtra := by
      intro w hw; dsimp only [arcExtras] at hw
      by_cases hlt : p.1.val < p.2.val
      · rw [ite_eq_left hlt] at hw; exact (List.mem_filter.mp hw).1
      · rw [ite_eq_right hlt] at hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact (List.mem_filter.mp hw1).1
        · exact (List.mem_filter.mp hw2).1
    have hin : ∀ w ∈ arcExtras p.1 p.2 idxExtra,
        0 < cyclicArcGap p.1 w ∧ cyclicArcGap p.1 w < cyclicArcGap p.1 p.2 := by
      intro w hw; dsimp only [arcExtras, cyclicArcGap] at hw ⊢
      have h1lt := p.1.isLt; have h2lt := p.2.isLt; have hwlt := w.isLt
      by_cases hlt : p.1.val < p.2.val
      · rw [ite_eq_left hlt] at hw
        have hcond := of_decide_eq_true (List.mem_filter.mp hw).2
        rw [ite_eq_left hlt, ite_eq_left hcond.1]; omega
      · rw [ite_eq_right hlt] at hw
        rw [ite_eq_right hlt]
        rcases List.mem_append.mp hw with hw1 | hw2
        · have hcond := of_decide_eq_true (List.mem_filter.mp hw1).2
          rw [ite_eq_left hcond]; omega
        · have hcond := of_decide_eq_true (List.mem_filter.mp hw2).2
          have hnot : ¬ p.1.val < w.val := by
            have hne := hinfo.1
            have : p.2.val < p.1.val := by omega
            omega
          rw [ite_eq_right hnot]; omega
    have hinc : (arcExtras p.1 p.2 idxExtra).Pairwise
        (fun a b => cyclicArcGap p.1 a < cyclicArcGap p.1 b) := by
      dsimp only [arcExtras]
      by_cases hlt : p.1.val < p.2.val
      · rw [ite_eq_left hlt]
        have hf := hpwEx.filter (fun k => decide (p.1.val < k.val ∧ k.val < p.2.val))
        refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hf
        have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
        have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
        dsimp only [cyclicArcGap]; rw [ite_eq_left ha'.1, ite_eq_left hb'.1]; omega
      · rw [ite_eq_right hlt]
        rw [List.pairwise_append]
        have hf1 := hpwEx.filter (fun k => decide (p.1.val < k.val))
        have hf2 := hpwEx.filter (fun k => decide (k.val < p.2.val))
        have hp2_lt : p.2.val < p.1.val := by have := hinfo.1; omega
        refine ⟨?_, ?_, ?_⟩
        · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hf1
          have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
          have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
          dsimp only [cyclicArcGap]; rw [ite_eq_left ha', ite_eq_left hb']; omega
        · refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hf2
          have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
          have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
          dsimp only [cyclicArcGap]
          rw [ite_eq_right (by omega : ¬ p.1.val < a.val), ite_eq_right (by omega : ¬ p.1.val < b.val)]
          omega
        · intro a ha b hb
          have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
          have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
          have halt := a.isLt
          dsimp only [cyclicArcGap]
          rw [ite_eq_left ha', ite_eq_right (by omega : ¬ p.1.val < b.val)]
          omega
    refine loaded_arc_gap_boost P.length p.1 p.2 (arcExtras p.1 p.2 idxExtra) hinfo.1 hdir hinc hin ?_ ?_ ?_
    · intro w hw
      have hwEx := of_decide_eq_true (List.mem_filter.mp (hmem_ex w hw)).2
      have hwNH := (Finset.mem_sdiff.mp hwEx).1
      rcases (Finset.mem_filter.mp hwNH).2 with ⟨h, hhH, hwh⟩
      have hne : p.1 ≠ w := fun he => (Finset.mem_sdiff.mp hwEx).2 (he ▸ hp1S0)
      exact (half_path_detour_gap_bound G C hmax H hdisj hH_conn P ht2 hP_nd hP_ch hP_sub
        p.1 w hne (Finset.mem_filter.mp hp1S0).2.1 (Finset.mem_filter.mp hp1S0).2.2 h hhH hwh).1
    · intro w hw
      have hwEx := of_decide_eq_true (List.mem_filter.mp (hmem_ex w hw)).2
      have hwNH := (Finset.mem_sdiff.mp hwEx).1
      rcases (Finset.mem_filter.mp hwNH).2 with ⟨h, hhH, hwh⟩
      have hne : p.2 ≠ w := fun he => (Finset.mem_sdiff.mp hwEx).2 (he ▸ hp2S0)
      exact (half_path_detour_gap_bound G C hmax H hdisj hH_conn P ht2 hP_nd hP_ch hP_sub
        p.2 w hne (Finset.mem_filter.mp hp2S0).2.1 (Finset.mem_filter.mp hp2S0).2.2 h hhH hwh).2
    · intro a b ha hb hab
      have haNH := (Finset.mem_sdiff.mp (of_decide_eq_true (List.mem_filter.mp (hmem_ex a ha)).2)).1
      have hbNH := (Finset.mem_sdiff.mp (of_decide_eq_true (List.mem_filter.mp (hmem_ex b hb)).2)).1
      exact hNH_step2 a b haNH hbNH hab
  -- Every `k ∈ idxExtra` belongs to `arcExtras p.1 p.2 idxExtra` for some `p ∈ cyclicPairs idxS0`:
  have hcover_ex : ∀ k ∈ idxExtra, ∃ p ∈ cyclicPairs idxS0, k ∈ arcExtras p.1 p.2 idxExtra := by
    intro k hk
    have hk_not_S0 : k ∉ idxS0 := by
      intro hmem
      have h1 := of_decide_eq_true (List.mem_filter.mp hmem).2
      have h2 := of_decide_eq_true (List.mem_filter.mp hk).2
      exact (Finset.mem_sdiff.mp h2).2 h1
    have haux_cov : ∀ (a : Fin c) (rest : List (Fin c)),
        (a :: rest).Pairwise (fun u v : Fin c => u.val < v.val) →
        k ∉ a :: rest → a.val < k.val →
        (∃ b ∈ rest, k.val < b.val) →
        ∃ p ∈ (a :: rest).zip rest, p.1.val < k.val ∧ k.val < p.2.val := by
      intro a rest
      induction rest generalizing a with
      | nil => intro _ _ _ ⟨_, hb, _⟩; simp at hb
      | cons b tl ih =>
        intro hp hnot hak ⟨z, hz, hkz⟩
        have hpc := List.pairwise_cons.mp hp
        by_cases hkb : k.val < b.val
        · exact ⟨(a, b), List.Mem.head _, hak, hkb⟩
        · have hbk : b.val < k.val := by
            have hne : k ≠ b := fun h => hnot (h ▸ List.Mem.tail _ (List.Mem.head _))
            have : k.val ≠ b.val := fun h => hne (Fin.ext h)
            omega
          have hex : ∃ z' ∈ tl, k.val < z'.val := by
            rcases List.mem_cons.mp hz with rfl | hz'
            · omega
            · exact ⟨z, hz', hkz⟩
          rcases ih b hpc.2 (fun h => hnot (List.Mem.tail _ h)) hbk hex with ⟨p, hp_mem, h1, h2⟩
          exact ⟨p, List.Mem.tail _ hp_mem, h1, h2⟩
    cases hS : idxS0 with
    | nil => rw [hS] at h2S0; simp at h2S0
    | cons a r =>
      cases r with
      | nil => rw [hS] at h2S0; simp at h2S0
      | cons b tl =>
        rw [hS] at hpwS0 hk_not_S0
        have hne_btl : b :: tl ≠ [] := by simp
        let last := (b :: tl).getLast hne_btl
        have hlast_mem : last ∈ b :: tl := List.getLast_mem hne_btl
        have ha_lt_last : a.val < last.val := (List.pairwise_cons.mp hpwS0).1 last hlast_mem
        have hwrap_mem : (last, a) ∈ cyclicPairs (a :: b :: tl) := by
          simp only [cyclicPairs]
          refine List.mem_iff_getElem.mpr ⟨(b :: tl).length, by simp, ?_⟩
          rw [List.getElem_zip]
          ext
          · dsimp only [last]; rw [List.getLast_eq_getElem]; rfl
          · rw [List.getElem_append_right (le_refl _)]; simp
        by_cases hmid : a.val < k.val ∧ k.val < last.val
        · rcases haux_cov a (b :: tl) hpwS0 hk_not_S0 hmid.1 ⟨last, hlast_mem, hmid.2⟩ with
            ⟨p, hp_zip, hp1, hp2⟩
          have hp_cyc : p ∈ cyclicPairs (a :: b :: tl) := by
            simp only [cyclicPairs]
            rcases List.mem_iff_getElem.mp hp_zip with ⟨i, hi, hget⟩
            have hlt_i : i < (b :: tl).length := by
              rw [List.length_zip] at hi; exact (lt_min_iff.mp hi).2
            have hi_cyc : i < ((a :: b :: tl).zip (b :: tl ++ [a])).length := by
              rw [List.length_zip]; simp only [List.length_cons, List.length_append]
              simp only [List.length_cons] at hlt_i; omega
            refine List.mem_iff_getElem.mpr ⟨i, hi_cyc, ?_⟩
            rw [List.getElem_zip] at hget ⊢
            rw [List.getElem_append_left hlt_i]
            exact hget
          refine ⟨p, hp_cyc, ?_⟩
          dsimp only [arcExtras]
          rw [ite_eq_left (by omega : p.1.val < p.2.val)]
          exact List.mem_filter.mpr ⟨hk, decide_eq_true ⟨hp1, hp2⟩⟩
        · refine ⟨(last, a), hwrap_mem, ?_⟩
          have hk_ne_a : k.val ≠ a.val := fun h => hk_not_S0 (Fin.ext h ▸ List.Mem.head _)
          have hk_ne_l : k.val ≠ last.val := fun h => hk_not_S0 (Fin.ext h ▸ List.Mem.tail _ hlast_mem)
          dsimp only [arcExtras]
          rw [ite_eq_right (by omega : ¬ last.val < a.val)]
          by_cases hka : k.val < a.val
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hk, decide_eq_true hka⟩)
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hk, decide_eq_true (by omega)⟩)
  -- Sum the per-arc boost over `cyclicPairs idxS0` and use `Finset.card_biUnion_le`:
  have hsum_ex : idxExtra.length ≤
      ((cyclicPairs idxS0).map (fun p => (arcExtras p.1 p.2 idxExtra).length)).sum := by
    have hsub : idxExtra.toFinset ⊆
        (cyclicPairs idxS0).toFinset.biUnion (fun p => (arcExtras p.1 p.2 idxExtra).toFinset) := by
      intro k hk
      rcases hcover_ex k (List.mem_toFinset.mp hk) with ⟨p, hp, hkp⟩
      exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, List.mem_toFinset.mpr hkp⟩
    have hcard1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hndEx] at hcard1
    have hcard2 := Finset.card_biUnion_le (s := (cyclicPairs idxS0).toFinset)
      (t := fun p => (arcExtras p.1 p.2 idxExtra).toFinset)
    have hsum_fin : (∑ p ∈ (cyclicPairs idxS0).toFinset, (arcExtras p.1 p.2 idxExtra).toFinset.card) ≤
        ((cyclicPairs idxS0).map (fun p => (arcExtras p.1 p.2 idxExtra).length)).sum := by
      have hcard_le_len : ∀ p : Fin c × Fin c,
          (arcExtras p.1 p.2 idxExtra).toFinset.card ≤ (arcExtras p.1 p.2 idxExtra).length :=
        fun p => List.toFinset_card_le _
      have hle1 : (∑ p ∈ (cyclicPairs idxS0).toFinset, (arcExtras p.1 p.2 idxExtra).toFinset.card) ≤
          ∑ p ∈ (cyclicPairs idxS0).toFinset, (arcExtras p.1 p.2 idxExtra).length :=
        Finset.sum_le_sum (fun p _ => hcard_le_len p)
      have hle2 : ∀ (ps : List (Fin c × Fin c)) (f : Fin c × Fin c → ℕ),
          (∑ p ∈ ps.toFinset, f p) ≤ (ps.map f).sum := by
        intro ps f
        induction ps with
        | nil => simp
        | cons q qs ih =>
          simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
          by_cases hq : q ∈ qs.toFinset
          · rw [Finset.insert_eq_of_mem hq]; omega
          · rw [Finset.sum_insert hq]; omega
      exact le_trans hle1 (hle2 _ _)
    exact le_trans hcard1 (le_trans hcard2 hsum_fin)
  have hlen_pairs : (cyclicPairs idxS0).length = idxS0.length := by
    cases hS : idxS0 with
    | nil => rw [hS] at h2S0; simp at h2S0
    | cons a r =>
      cases r with
      | nil => rw [hS] at h2S0; simp at h2S0
      | cons b tl => simp [cyclicPairs]
  have hsum_le : ∀ (ps : List (Fin c × Fin c)) (f1 f2 : Fin c × Fin c → ℕ),
      (∀ p ∈ ps, f1 p ≤ f2 p) → (ps.map f1).sum ≤ (ps.map f2).sum := by
    intro ps f1 f2 hle
    induction ps with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle x (List.Mem.head _)
      have h2 := ih (fun p hp => hle p (List.Mem.tail _ hp))
      omega
  have htotal_sum :
      (P.length + 1) * (cyclicPairs idxS0).length +
        2 * ((cyclicPairs idxS0).map (fun p => (arcExtras p.1 p.2 idxExtra).length)).sum =
      ((cyclicPairs idxS0).map (fun p => P.length + 1 + 2 * (arcExtras p.1 p.2 idxExtra).length)).sum := by
    generalize cyclicPairs idxS0 = ps
    induction ps with
    | nil => simp
    | cons q qs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      have hmul : (P.length + 1) * (qs.length + 1) = (P.length + 1) * qs.length + (P.length + 1) := by ring
      omega
  have hboost_main : (P.length + 1) * S0.card + 2 * (NH \ S0).card ≤ c := by
    have hstep_sum := hsum_le (cyclicPairs idxS0) _ _ harc_boost
    rw [hsum_c, ← htotal_sum, hlen_pairs, hS0_len] at hstep_sum
    omega
  refine ⟨hboost_main, ?_⟩
  intro κ hH_iso hconn
  -- Since `2 * NH.card ≤ (P.length + 1) * S0.card + 2 * (NH \ S0).card ≤ c` and `2 ≤ S0.card`,
  -- we immediately get `NH.card < c = C.vertexFinset.card`, so `C \ NH` is nonempty!
  have hNH_card_split : NH.card = S0.card + (NH \ S0).card := by
    have := Finset.card_sdiff_add_card_eq_card hS0_sub_NH; omega
  have hNH_lt_c : NH.card < c := by
    have : 3 * S0.card + 2 * (NH \ S0).card ≤ c := by
      have hmul : 3 * S0.card ≤ (P.length + 1) * S0.card := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hκ_le : κ ≤ NH.card := by
    by_contra hlt
    push Not at hlt
    have hG_NH : (G.induce {w : V | w ∉ NH}).Connected := hconn NH hlt
    have hv0H : v0 ∈ H := hP_sub _ (List.getElem_mem _)
    have hv0_not_NH : v0 ∉ NH := fun hm =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hm).1 hv0H
    have hC_sdiff_ne : (C.vertexFinset \ NH).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : C.vertexFinset ⊆ NH := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [C.card_vertexFinset] at hle; omega
    rcases hC_sdiff_ne with ⟨wC, hwC⟩
    have hwC_not_NH : wC ∉ NH := (Finset.mem_sdiff.mp hwC).2
    have hwC_not_H : wC ∉ H := fun hH =>
      Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hwC).1 hH
    rcases hG_NH.preconnected ⟨v0, hv0_not_NH⟩ ⟨wC, hwC_not_NH⟩ with ⟨w⟩
    rcases walk_crosses_partition (fun u : {w : V | w ∉ NH} => u.1 ∈ H) w hv0H hwC_not_H with
      ⟨a, b, haH, hb_notH, hab⟩
    have hbC : b.1 ∈ C.vertexFinset := by
      rcases hH_iso a.1 haH b.1 hab with hH | hC
      · exact absurd hH hb_notH
      · exact hC
    exact b.2 (Finset.mem_filter.mpr ⟨hbC, a.1, haH, hab⟩)
  exact ⟨hκ_le, by omega⟩

end MorpheusCD19
