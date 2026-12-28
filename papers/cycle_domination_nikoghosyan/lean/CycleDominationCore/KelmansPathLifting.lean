/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CycleDominationCore.RefinementsDefs

/-!
# Paper #19 Constructive Kelmans Path Lifting (`sol_03` & `sol_04`)

Pure-Init, choice-free (`0 Classical.choice`, `0 sorryAx`) constructive 4-case proof of
universal Kelmans simple-path lifting over arbitrary simple graphs (`sol_03`) together with
the sharp 6-vertex 2-connected counterexample `G_6` (`sol_04`) proving necessity of `uv ∈ E(G)`.
-/

@[expose] public section

namespace CycleDominationCore

private theorem getLast?_append_right {V : Type} :
    forall (l r : List V), r ≠ [] -> (l ++ r).getLast? = r.getLast?
  | [], _, _ => rfl
  | [_], _ :: _, _ => rfl
  | _ :: y :: rest, r, hr => by
      simp only [List.cons_append, List.getLast?_cons_cons]
      exact getLast?_append_right (y :: rest) r hr

private theorem head?_append_left {V : Type} :
    forall (l r : List V) (x : V), l.head? = some x -> (l ++ r).head? = some x
  | [], _, _, h => nomatch h
  | _ :: _, _, _, h => h

private theorem list_split_last {V : Type} :
    forall (l : List V), l ≠ [] -> exists init : List V, exists last : V, l = init ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
      let ⟨init, last, heq⟩ := list_split_last (b :: rest) (by simp)
      ⟨a :: init, last, by simp [heq]⟩

theorem mem_split_list {V : Type} [DecidableEq V] :
    forall (l : List V) (x : V), x ∈ l -> exists l1 l2 : List V, l = l1 ++ x :: l2
  | [], _, h => nomatch h
  | a :: rest, x, h => by
      rcases dec_split (P := a = x) with hax | hax
      · subst hax; exact ⟨[], rest, rfl⟩
      · have hm : x ∈ rest := by
          cases h with
          | head => exact absurd rfl hax
          | tail _ ht => exact ht
        have ⟨l1, l2, heq⟩ := mem_split_list rest x hm
        exact ⟨a :: l1, l2, by simp [heq]⟩

private theorem nodup_append_iff {V : Type} :
    forall (l r : List V),
      IsNodup (l ++ r) <-> IsNodup l /\ IsNodup r /\ (forall x, x ∈ l -> x ∉ r)
  | [], r => by simp [IsNodup]
  | a :: rest, r => by
      simp only [List.cons_append, IsNodup, List.mem_append, List.mem_cons]
      rw [nodup_append_iff rest r]
      constructor
      · intro ⟨hna, hnd_rest, hnd_r, hdisj⟩
        refine ⟨⟨fun hm => hna (Or.inl hm), hnd_rest⟩, hnd_r, ?_⟩
        intro x hx hxr
        rcases hx with rfl | hxt
        · exact hna (Or.inr hxr)
        · exact hdisj x hxt hxr
      · intro ⟨⟨hna_rest, hnd_rest⟩, hnd_r, hdisj⟩
        refine ⟨?_, hnd_rest, hnd_r, fun x hx => hdisj x (Or.inr hx)⟩
        intro hm
        rcases hm with h1 | h2
        · exact hna_rest h1
        · exact hdisj a (Or.inl rfl) h2

private theorem nodup_reverse {V : Type} : forall (l : List V), IsNodup l -> IsNodup l.reverse
  | [], _ => trivial
  | a :: rest, ⟨hna, hnd⟩ => by
      simp only [List.reverse_cons]
      rw [nodup_append_iff]
      refine ⟨nodup_reverse rest hnd, ⟨by simp, trivial⟩, ?_⟩
      intro x hx hm
      have hxa : x = a := by simpa using hm
      subst hxa
      exact hna (List.mem_reverse.mp hx)

private theorem kelmansAdj_symm {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (hsymm : forall a b, adj a b = adj b a) (u v a b : V) :
    kelmansAdj adj u v a b = kelmansAdj adj u v b a := by
  unfold kelmansAdj
  rcases dec_split (P := a = u) with hau | hau
  · rcases dec_split (P := b = u) with hbu | hbu
    · rw [hau, hbu]
    · rcases dec_split (P := b = v) with hbv | hbv
      · rw [hau, hbv]; simp [isPrivU, hsymm]
      · simp only [hau, hbu, hbv, decide_true, decide_false, Bool.true_and, Bool.false_and,
                   Bool.false_eq_true, ↓reduceIte]
        rcases dec_split (P := u = v) with huv | huv
        · rw [huv]; simp [isPrivU, hsymm]
        · simp [huv, hsymm]
  · rcases dec_split (P := b = u) with hbu | hbu
    · rcases dec_split (P := a = v) with hav | hav
      · rw [hbu, hav]; simp [isPrivU, hsymm]
      · simp only [hau, hbu, hav, decide_true, decide_false, Bool.true_and, Bool.false_and,
                   Bool.false_eq_true, ↓reduceIte]
        rcases dec_split (P := u = v) with huv | huv
        · rw [huv]; simp [isPrivU, hsymm]
        · simp [huv, hsymm]
    · rcases dec_split (P := a = v) with hav | hav
      · rcases dec_split (P := b = v) with hbv | hbv
        · rw [hav, hbv]
        · simp [hbu, hav, hbv, hsymm]
      · rcases dec_split (P := b = v) with hbv | hbv
        · simp [hau, hav, hbv, hsymm]
        · simp [hau, hbu, hav, hbv, hsymm]

private theorem kelmansAdj_no_v {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (u v a b : V) (hav : a ≠ v) (hbv : b ≠ v)
    (h : kelmansAdj adj u v a b = true) : adj a b = true := by
  unfold kelmansAdj at h
  simp only [hav, hbv, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  rcases dec_split (P := a = u) with hau | hau
  · subst hau
    rcases hpb : isPrivU adj a v b with _ | _
    · rcases dec_split (P := b = a) with hbu | hbu
      · subst hbu
        simp [hpb] at h; exact h
      · simp [hpb, hbu] at h; exact h
    · simp [hpb] at h
  · rcases dec_split (P := b = u) with hbu | hbu
    · subst hbu
      rcases hpa : isPrivU adj b v a with _ | _
      · simp [hau, hpa] at h; exact h
      · simp [hau, hpa] at h
    · simp [hau, hbu] at h; exact h

private theorem kelmansAdj_u_nbr {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (hloop : forall a, adj a a = false) (u v z : V) (huv : u ≠ v) (hzv : z ≠ v)
    (h : kelmansAdj adj u v u z = true) : adj u z = true /\ adj v z = true := by
  unfold kelmansAdj at h
  have hpu : isPrivU adj u v u = false := by simp [isPrivU, hloop]
  rcases hpz : isPrivU adj u v z with _ | _
  · rcases dec_split (P := z = u) with hzu | hzu
    · rw [hzu] at h
      simp [hpu, huv] at h
      rw [hloop] at h; cases h
    · simp [hpz, hzu, huv, hzv] at h
      refine ⟨h, ?_⟩
      cases hvz : adj v z
      · exfalso
        have hp : isPrivU adj u v z = true := by simp [isPrivU, h, hvz, hzv]
        rw [hp] at hpz; cases hpz
      · rfl
  · simp [hpz] at h

private theorem kelmansAdj_v_new {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (hloop : forall a, adj a a = false) (u v w : V) (huv : u ≠ v)
    (h : kelmansAdj adj u v v w = true) (hn : adj v w = false) :
    adj u w = true /\ w ≠ v /\ w ≠ u := by
  unfold kelmansAdj at h
  have hvu : v ≠ u := fun e => huv e.symm
  have hpv : isPrivU adj u v v = false := by simp [isPrivU]
  have hpu : isPrivU adj u v u = false := by simp [isPrivU, hloop]
  rcases dec_split (P := w = u) with hwu | hwu
  · subst hwu
    simp [hvu, hpv, hpu] at h
    rw [hn] at h; cases h
  · rcases hpw : isPrivU adj u v w with _ | _
    · simp [hvu, hwu, hpv, hpw] at h
      rw [hn] at h; cases h
    · simp [isPrivU] at hpw
      exact ⟨hpw.1.1, hpw.2, hwu⟩

private theorem kelmansAdj_u_from_orig {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (hloop : forall a, adj a a = false) (u v z : V) (huv : u ≠ v) (hzv : z ≠ v)
    (h : kelmansAdj adj u v z u = true) (hsymm : forall a b, adj a b = adj b a) :
    adj z u = true /\ adj z v = true := by
  rw [kelmansAdj_symm adj hsymm] at h
  have ⟨h1, h2⟩ := kelmansAdj_u_nbr adj hloop u v z huv hzv h
  rw [hsymm] at h1 h2
  exact ⟨h1, h2⟩

private theorem walk_append {V : Type} (adj : V -> V -> Bool) :
    forall (l r : List V) (a b : V),
      IsWalk adj (l ++ [a]) -> IsWalk adj (b :: r) -> adj a b = true ->
      IsWalk adj (l ++ a :: b :: r)
  | [], _, _, _, _, hr, hab => ⟨hab, hr⟩
  | [_], _, _, _, hl, hr, hab => ⟨hl.1, hab, hr⟩
  | _ :: y :: rest, r, a, b, hl, hr, hab =>
      ⟨hl.1, walk_append adj (y :: rest) r a b hl.2 hr hab⟩

private theorem walk_split_mid {V : Type} (adj : V -> V -> Bool) :
    forall (l r : List V) (m : V),
      IsWalk adj (l ++ m :: r) -> IsWalk adj (l ++ [m]) /\ IsWalk adj (m :: r)
  | [], _, _, h => ⟨trivial, h⟩
  | [_], _, _, h => ⟨⟨h.1, trivial⟩, h.2⟩
  | _ :: y :: rest, r, m, h =>
      let ⟨h1, h2⟩ := walk_split_mid adj (y :: rest) r m h.2
      ⟨⟨h.1, h1⟩, h2⟩

private theorem walk_reverse {V : Type} (adj : V -> V -> Bool)
    (hsymm : forall a b, adj a b = adj b a) :
    forall (l : List V), IsWalk adj l -> IsWalk adj l.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
      have hrec := walk_reverse adj hsymm (b :: rest) h.2
      simp only [List.reverse_cons] at hrec ⊢
      have hab : adj b a = true := by rw [hsymm]; exact h.1
      simpa [List.append_assoc] using walk_append adj rest.reverse [] b a hrec trivial hab

private theorem walk_no_v_transfer {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (u v : V) :
    forall (l : List V), v ∉ l -> IsWalk (kelmansAdj adj u v) l -> IsWalk adj l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: rest, hnv, hw => by
      have hav : a ≠ v := fun e => hnv (by simp [e])
      have hbv : b ≠ v := fun e => hnv (by simp [e])
      have hnv' : v ∉ (b :: rest) := fun hm => hnv (List.mem_cons_of_mem a hm)
      exact ⟨kelmansAdj_no_v adj u v a b hav hbv hw.1,
             walk_no_v_transfer adj u v (b :: rest) hnv' hw.2⟩

private theorem walk_of_append_tail {V : Type} (adj : V -> V -> Bool) :
    forall (l : List V) (a : V), IsWalk adj (l ++ [a]) -> IsWalk adj l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: y :: rest, a, h => ⟨h.1, walk_of_append_tail adj (y :: rest) a h.2⟩

private theorem walk_drop_last_edge {V : Type} (adj : V -> V -> Bool) :
    forall (l : List V) (a b : V),
      IsWalk adj (l ++ [a, b]) -> IsWalk adj (l ++ [a]) /\ adj a b = true
  | [], _, _, h => ⟨trivial, h.1⟩
  | [_], _, _, h => ⟨⟨h.1, trivial⟩, h.2.1⟩
  | _ :: y :: rest, a, b, h =>
      let ⟨h1, h2⟩ := walk_drop_last_edge adj (y :: rest) a b h.2
      ⟨⟨h.1, h1⟩, h2⟩

private theorem walk_prefix {V : Type} (adj : V -> V -> Bool) :
    forall (l r : List V), IsWalk adj (l ++ r) -> IsWalk adj l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: y :: rest, r, h => ⟨h.1, walk_prefix adj (y :: rest) r h.2⟩

private theorem simplePath_reverse {V : Type} (adj : V -> V -> Bool)
    (hsymm : forall a b, adj a b = adj b a) (x y : V) (p : List V)
    (hp : IsSimplePath adj x y p) : IsSimplePath adj y x p.reverse :=
  ⟨by rw [List.head?_reverse]; exact hp.2.1,
   by rw [List.getLast?_reverse]; exact hp.1,
   walk_reverse adj hsymm p hp.2.2.1,
   nodup_reverse p hp.2.2.2⟩

private theorem nodup_5part_decompose {V : Type} (A B C : List V) (u v : V)
    (h : IsNodup (A ++ (u :: (B ++ (v :: C))))) :
    IsNodup A /\ IsNodup B /\ IsNodup C /\
    u ∉ A /\ u ∉ B /\ u ∉ C /\ v ∉ A /\ v ∉ B /\ v ∉ C /\ u ≠ v /\
    (forall z, z ∈ A -> z ∉ B /\ z ∉ C) /\ (forall z, z ∈ B -> z ∉ C) := by
  have h1 := (nodup_append_iff A (u :: (B ++ (v :: C)))).mp h
  have ⟨hu_not_BC, hnd_BC⟩ := h1.2.1
  have h2 := (nodup_append_iff B (v :: C)).mp hnd_BC
  have ⟨hv_not_C, hnd_C⟩ := h2.2.1
  refine ⟨h1.1, h2.1, hnd_C, ?_, ?_, ?_, ?_, ?_, hv_not_C, ?_, ?_, ?_⟩
  · intro hm; exact h1.2.2 u hm (by simp)
  · intro hm; exact hu_not_BC (by simp [hm])
  · intro hm; exact hu_not_BC (by simp [hm])
  · intro hm; exact h1.2.2 v hm (by simp)
  · intro hm; exact h2.2.2 v hm (by simp)
  · intro heq; subst heq; exact hu_not_BC (by simp)
  · intro z hz; exact ⟨fun hb => h1.2.2 z hz (by simp [hb]), fun hc => h1.2.2 z hz (by simp [hc])⟩
  · intro z hz hc; exact h2.2.2 z hz (by simp [hc])

private theorem nodup_5part_build {V : Type} (A B C : List V) (u v : V)
    (hA : IsNodup A) (hB : IsNodup B) (hC : IsNodup C)
    (huA : u ∉ A) (huB : u ∉ B) (huC : u ∉ C)
    (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C) (huv : u ≠ v)
    (hAB : forall z, z ∈ A -> z ∉ B) (hAC : forall z, z ∈ A -> z ∉ C)
    (hBC : forall z, z ∈ B -> z ∉ C) :
    IsNodup (A ++ (u :: (B ++ (v :: C)))) := by
  rw [nodup_append_iff]
  refine ⟨hA, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hm
      rcases List.mem_append.mp hm with hb | hvc
      · exact huB hb
      · cases hvc with
        | head => exact huv rfl
        | tail _ hc => exact huC hc
    · rw [nodup_append_iff]
      refine ⟨hB, ⟨hvC, hC⟩, ?_⟩
      intro z hz hm
      cases hm with
      | head => exact hvB hz
      | tail _ hc => exact hBC z hz hc
  · intro z hz hm
    cases hm with
    | head => exact huA hz
    | tail _ hrest =>
        rcases List.mem_append.mp hrest with hb | hvc
        · exact hAB z hz hb
        · cases hvc with
          | head => exact hvA hz
          | tail _ hc => exact hAC z hz hc

private theorem lift_u_before_v {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (hsymm : forall a b, adj a b = adj b a) (hloop : forall a, adj a a = false)
    (u v x y : V) (huv : u ≠ v)
    (L M suff : List V) (l0 s0 : V)
    (hLne : (L ++ [l0]).head? = some x)
    (hSne : (s0 :: suff).getLast? = some y)
    (hw : IsWalk (kelmansAdj adj u v) ((L ++ [l0]) ++ (u :: (M ++ (v :: s0 :: suff)))))
    (hnd : IsNodup ((L ++ [l0]) ++ (u :: (M ++ (v :: s0 :: suff)))))
    (h_one_new :
      (adj v s0 = false /\ (M = [] \/ exists M' m_last, M = M' ++ [m_last] /\ adj v m_last = true)) \/
      (adj v s0 = true /\ exists M' m_last, M = M' ++ [m_last] /\ adj v m_last = false)) :
    exists q : List V, IsSimplePath adj x y q /\
      q.length = ((L ++ [l0]) ++ (u :: (M ++ (v :: s0 :: suff)))).length := by
  have ⟨hndL, hndM, hndS, huL, huM, huS, hvL, hvM, hvS, _, hL_MS, hMS⟩ :=
    nodup_5part_decompose (L ++ [l0]) M (s0 :: suff) u v hnd
  have hw_L_u := (walk_split_mid (kelmansAdj adj u v) (L ++ [l0]) (M ++ (v :: s0 :: suff)) u hw).1
  have hw_L_only : IsWalk adj (L ++ [l0]) :=
    walk_no_v_transfer adj u v _ hvL (walk_of_append_tail _ _ u hw_L_u)
  have hl0_u_k : kelmansAdj adj u v l0 u = true :=
    (walk_drop_last_edge (kelmansAdj adj u v) L l0 u (by simpa [List.append_assoc] using hw_L_u)).2
  have hl0_ne_v : l0 ≠ v := fun e => hvL (by simp [e])
  have ⟨hl0_u, hl0_v⟩ := kelmansAdj_u_from_orig adj hloop u v l0 huv hl0_ne_v hl0_u_k hsymm
  have hw_after_u : IsWalk (kelmansAdj adj u v) ((u :: M) ++ (v :: s0 :: suff)) := by
    have h1 := (walk_split_mid (kelmansAdj adj u v) (L ++ [l0]) (M ++ (v :: s0 :: suff)) u hw).2
    simpa [List.cons_append] using h1
  have hw_v_S : IsWalk (kelmansAdj adj u v) (v :: s0 :: suff) :=
    (walk_split_mid (kelmansAdj adj u v) (u :: M) (s0 :: suff) v hw_after_u).2
  have hw_S_only : IsWalk adj (s0 :: suff) := walk_no_v_transfer adj u v _ hvS hw_v_S.2
  rcases h_one_new with ⟨hs0_new, hMcase⟩ | ⟨hs0_old, M', m_last, hMeq, hmlast_new⟩
  · have ⟨hu_s0, _, _⟩ := kelmansAdj_v_new adj hloop u v s0 huv hw_v_S.1 hs0_new
    refine ⟨(L ++ [l0]) ++ (v :: (M.reverse ++ (u :: s0 :: suff))), ?_, ?_⟩
    · refine ⟨head?_append_left (L ++ [l0]) _ x hLne, ?_, ?_, ?_⟩
      · have h1 := getLast?_append_right ((L ++ [l0]) ++ v :: M.reverse ++ [u]) (s0 :: suff) (by simp)
        simpa [List.append_assoc] using h1.trans hSne
      · rcases hMcase with rfl | ⟨M', m_last, rfl, hmlast_old⟩
        · have huv_k : kelmansAdj adj u v u v = true := hw_after_u.1
          have huv_orig : adj u v = true := by
            unfold kelmansAdj at huv_k
            have hpu : isPrivU adj u v u = false := by simp [isPrivU, hloop]
            have hpv : isPrivU adj u v v = false := by simp [isPrivU]
            have hvu : v ≠ u := fun e => huv e.symm
            simp [hpv, hpu, huv, hvu] at huv_k; exact huv_k
          have hvu_orig : adj v u = true := by rw [hsymm]; exact huv_orig
          have hw_all := walk_append adj L (u :: s0 :: suff) l0 v hw_L_only ⟨hvu_orig, hu_s0, hw_S_only⟩ hl0_v
          simpa [List.append_assoc] using hw_all
        · have hw_uM : IsWalk (kelmansAdj adj u v) (u :: (M' ++ [m_last])) :=
            walk_prefix _ (u :: (M' ++ [m_last])) (v :: s0 :: suff) hw_after_u
          have hw_uM_orig : IsWalk adj (u :: (M' ++ [m_last])) := by
            apply walk_no_v_transfer adj u v _ _ hw_uM
            intro hm; cases hm with
            | head => exact huv rfl
            | tail _ ht => exact hvM ht
          have hw_uM_rev : IsWalk adj ((m_last :: M'.reverse) ++ [u]) := by
            have hr := walk_reverse adj hsymm _ hw_uM_orig
            simpa [List.reverse_append, List.append_assoc] using hr
          have hw_v_mrev_u : IsWalk adj ((v :: m_last :: M'.reverse) ++ [u]) := by
            have hstep : IsWalk adj (v :: m_last :: (M'.reverse ++ [u])) := ⟨hmlast_old, hw_uM_rev⟩
            simpa [List.cons_append] using hstep
          have hw_v_mrev_uS : IsWalk adj (v :: ((M' ++ [m_last]).reverse ++ (u :: s0 :: suff))) := by
            have h1 := walk_append adj (v :: m_last :: M'.reverse) suff u s0 hw_v_mrev_u hw_S_only hu_s0
            simpa [List.reverse_append, List.append_assoc] using h1
          have hw_all := walk_append adj L _ l0 v hw_L_only hw_v_mrev_uS hl0_v
          simpa [List.append_assoc] using hw_all
      · exact nodup_5part_build (L ++ [l0]) M.reverse (s0 :: suff) v u hndL (nodup_reverse M hndM) hndS
          hvL (fun hm => hvM (List.mem_reverse.mp hm)) hvS
          huL (fun hm => huM (List.mem_reverse.mp hm)) huS (fun e => huv e.symm)
          (fun z hz hm => (hL_MS z hz).1 (List.mem_reverse.mp hm))
          (fun z hz => (hL_MS z hz).2)
          (fun z hz => hMS z (List.mem_reverse.mp hz))
    · simp [List.length_append]
  · subst hMeq
    have hw_M_v : IsWalk (kelmansAdj adj u v) ((u :: (M' ++ [m_last])) ++ [v]) :=
      (walk_split_mid (kelmansAdj adj u v) (u :: (M' ++ [m_last])) (s0 :: suff) v hw_after_u).1
    have hmlast_v_k : kelmansAdj adj u v m_last v = true :=
      (walk_drop_last_edge (kelmansAdj adj u v) (u :: M') m_last v
        (by simpa [List.append_assoc] using hw_M_v)).2
    have hvm_k : kelmansAdj adj u v v m_last = true := by rw [kelmansAdj_symm adj hsymm]; exact hmlast_v_k
    have ⟨hu_mlast, _, _⟩ := kelmansAdj_v_new adj hloop u v m_last huv hvm_k hmlast_new
    have hw_uM : IsWalk (kelmansAdj adj u v) (u :: (M' ++ [m_last])) :=
      walk_of_append_tail _ (u :: (M' ++ [m_last])) v hw_M_v
    have hM_walk_k : IsWalk (kelmansAdj adj u v) (M' ++ [m_last]) := by
      cases M' with | nil => trivial | cons _ _ => exact hw_uM.2
    have hM_walk_orig : IsWalk adj (M' ++ [m_last]) := walk_no_v_transfer adj u v _ hvM hM_walk_k
    have hM_rev_orig : IsWalk adj (m_last :: M'.reverse) := by
      have hr := walk_reverse adj hsymm _ hM_walk_orig
      simpa [List.reverse_append] using hr
    have hm0_v : exists Mrev_init m0,
        (M' ++ [m_last]).reverse = Mrev_init ++ [m0] /\ adj m0 v = true := by
      cases M' with
      | nil =>
          have hml_ne_v : m_last ≠ v := fun e => hvM (by simp [e])
          have h1 := kelmansAdj_u_nbr adj hloop u v m_last huv hml_ne_v hw_uM.1
          rw [hmlast_new] at h1; cases h1.2
      | cons m0 M'' =>
          have hm0_ne_v : m0 ≠ v := fun e => hvM (by simp [e])
          have ⟨_, hv_m0⟩ := kelmansAdj_u_nbr adj hloop u v m0 huv hm0_ne_v hw_uM.1
          have hm0_v' : adj m0 v = true := by rw [hsymm]; exact hv_m0
          exact ⟨(M'' ++ [m_last]).reverse, m0, by simp [List.reverse_cons], hm0_v'⟩
    rcases hm0_v with ⟨Mrev_init, m0, hMrev_eq, hm0_v_adj⟩
    refine ⟨(L ++ [l0]) ++ (u :: ((M' ++ [m_last]).reverse ++ (v :: s0 :: suff))), ?_, ?_⟩
    · refine ⟨head?_append_left (L ++ [l0]) _ x hLne, ?_, ?_, ?_⟩
      · have h1 := getLast?_append_right ((L ++ [l0]) ++ u :: (M' ++ [m_last]).reverse ++ [v]) (s0 :: suff) (by simp)
        simpa [List.append_assoc] using h1.trans hSne
      · have hw_u_Mrev : IsWalk adj (u :: (M' ++ [m_last]).reverse) := by
          have hstep : IsWalk adj (u :: m_last :: M'.reverse) := ⟨hu_mlast, hM_rev_orig⟩
          simpa [List.reverse_append] using hstep
        have hw_u_Mrev' : IsWalk adj ((u :: Mrev_init) ++ [m0]) := by simpa [hMrev_eq] using hw_u_Mrev
        have hw_u_Mrev_vS : IsWalk adj (u :: ((M' ++ [m_last]).reverse ++ (v :: s0 :: suff))) := by
          have h1 := walk_append adj (u :: Mrev_init) (s0 :: suff) m0 v hw_u_Mrev' ⟨hs0_old, hw_S_only⟩ hm0_v_adj
          simpa [hMrev_eq, List.append_assoc] using h1
        have hw_all := walk_append adj L _ l0 u hw_L_only hw_u_Mrev_vS hl0_u
        simpa [List.append_assoc] using hw_all
      · exact nodup_5part_build (L ++ [l0]) (M' ++ [m_last]).reverse (s0 :: suff) u v
          hndL (nodup_reverse _ hndM) hndS
          huL (fun hm => huM (List.mem_reverse.mp hm)) huS
          hvL (fun hm => hvM (List.mem_reverse.mp hm)) hvS huv
          (fun z hz hm => (hL_MS z hz).1 (List.mem_reverse.mp hm))
          (fun z hz => (hL_MS z hz).2)
          (fun z hz => hMS z (List.mem_reverse.mp hz))
    · simp only [List.length_append, List.length_cons, List.length_reverse]

private theorem lift_swap_two_new {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (hsymm : forall a b, adj a b = adj b a) (hloop : forall a, adj a a = false)
    (u v x y : V) (huv : u ≠ v)
    (L M suff : List V) (l0 m_last s0 : V)
    (hLne : (L ++ [l0]).head? = some x)
    (hSne : (s0 :: suff).getLast? = some y)
    (hw : IsWalk (kelmansAdj adj u v) ((L ++ [l0]) ++ (u :: ((M ++ [m_last]) ++ (v :: s0 :: suff)))))
    (hnd : IsNodup ((L ++ [l0]) ++ (u :: ((M ++ [m_last]) ++ (v :: s0 :: suff)))))
    (hmlast_new : adj v m_last = false) (hs0_new : adj v s0 = false) :
    exists q : List V, IsSimplePath adj x y q /\
      q.length = ((L ++ [l0]) ++ (u :: ((M ++ [m_last]) ++ (v :: s0 :: suff)))).length := by
  have ⟨hndL, hndM, hndS, huL, huM, huS, hvL, hvM, hvS, _, hL_MS, hMS⟩ :=
    nodup_5part_decompose (L ++ [l0]) (M ++ [m_last]) (s0 :: suff) u v hnd
  have hw_L_u := (walk_split_mid (kelmansAdj adj u v) (L ++ [l0]) ((M ++ [m_last]) ++ (v :: s0 :: suff)) u hw).1
  have hw_L_only : IsWalk adj (L ++ [l0]) :=
    walk_no_v_transfer adj u v _ hvL (walk_of_append_tail _ _ u hw_L_u)
  have hl0_u_k : kelmansAdj adj u v l0 u = true :=
    (walk_drop_last_edge (kelmansAdj adj u v) L l0 u (by simpa [List.append_assoc] using hw_L_u)).2
  have hl0_ne_v : l0 ≠ v := fun e => hvL (by simp [e])
  have ⟨_, hl0_v⟩ := kelmansAdj_u_from_orig adj hloop u v l0 huv hl0_ne_v hl0_u_k hsymm
  have hw_after_u : IsWalk (kelmansAdj adj u v) ((u :: (M ++ [m_last])) ++ (v :: s0 :: suff)) := by
    have h1 := (walk_split_mid (kelmansAdj adj u v) (L ++ [l0]) ((M ++ [m_last]) ++ (v :: s0 :: suff)) u hw).2
    simpa [List.cons_append] using h1
  have hw_uM_v := (walk_split_mid (kelmansAdj adj u v) (u :: (M ++ [m_last])) (s0 :: suff) v hw_after_u).1
  have hw_v_S := (walk_split_mid (kelmansAdj adj u v) (u :: (M ++ [m_last])) (s0 :: suff) v hw_after_u).2
  have hw_S_only : IsWalk adj (s0 :: suff) := walk_no_v_transfer adj u v _ hvS hw_v_S.2
  have ⟨hu_s0, _, _⟩ := kelmansAdj_v_new adj hloop u v s0 huv hw_v_S.1 hs0_new
  have hmlast_v_k : kelmansAdj adj u v m_last v = true :=
    (walk_drop_last_edge (kelmansAdj adj u v) (u :: M) m_last v
      (by simpa [List.append_assoc] using hw_uM_v)).2
  have hvm_k : kelmansAdj adj u v v m_last = true := by rw [kelmansAdj_symm adj hsymm]; exact hmlast_v_k
  have ⟨hu_mlast, _, _⟩ := kelmansAdj_v_new adj hloop u v m_last huv hvm_k hmlast_new
  have hmlast_u : adj m_last u = true := by rw [hsymm]; exact hu_mlast
  have hw_uM : IsWalk (kelmansAdj adj u v) (u :: (M ++ [m_last])) :=
    walk_of_append_tail _ _ v hw_uM_v
  have hw_M_k : IsWalk (kelmansAdj adj u v) (M ++ [m_last]) := by
    cases M with | nil => trivial | cons _ _ => exact hw_uM.2
  have hw_M_only : IsWalk adj (M ++ [m_last]) := walk_no_v_transfer adj u v _ hvM hw_M_k
  have hv_headM : IsWalk adj (v :: (M ++ [m_last])) := by
    cases M with
    | nil =>
        have hml_ne_v : m_last ≠ v := fun e => hvM (by simp [e])
        have h1 := kelmansAdj_u_nbr adj hloop u v m_last huv hml_ne_v hw_uM.1
        rw [hmlast_new] at h1; cases h1.2
    | cons m0 M' =>
        have hm0_ne_v : m0 ≠ v := fun e => hvM (by simp [e])
        have ⟨_, hv_m0⟩ := kelmansAdj_u_nbr adj hloop u v m0 huv hm0_ne_v hw_uM.1
        exact ⟨hv_m0, hw_M_only⟩
  refine ⟨(L ++ [l0]) ++ (v :: ((M ++ [m_last]) ++ (u :: s0 :: suff))), ?_, ?_⟩
  · refine ⟨head?_append_left (L ++ [l0]) _ x hLne, ?_, ?_, ?_⟩
    · have h1 := getLast?_append_right ((L ++ [l0]) ++ v :: (M ++ [m_last]) ++ [u]) (s0 :: suff) (by simp)
      simpa [List.append_assoc] using h1.trans hSne
    · have hw_vMuS : IsWalk adj (v :: ((M ++ [m_last]) ++ (u :: s0 :: suff))) := by
        have h1 := walk_append adj (v :: M) (s0 :: suff) m_last u
          (by simpa [List.cons_append] using hv_headM) ⟨hu_s0, hw_S_only⟩ hmlast_u
        simpa [List.append_assoc] using h1
      have hw_all := walk_append adj L _ l0 v hw_L_only hw_vMuS hl0_v
      simpa [List.append_assoc] using hw_all
    · exact nodup_5part_build (L ++ [l0]) (M ++ [m_last]) (s0 :: suff) v u
        hndL hndM hndS hvL hvM hvS huL huM huS (fun e => huv e.symm)
        (fun z hz => (hL_MS z hz).1) (fun z hz => (hL_MS z hz).2) hMS
  · simp [List.length_append]

private theorem lift_when_u_in_pref {V : Type} [DecidableEq V] (adj : V -> V -> Bool)
    (hsymm : forall a b, adj a b = adj b a) (hloop : forall a, adj a a = false)
    (u v x y : V) (huv : u ≠ v) (hux : u ≠ x) (hvy : v ≠ y)
    (pref suff : List V) (hp : IsSimplePath (kelmansAdj adj u v) x y (pref ++ v :: suff))
    (hu_pref : u ∈ pref) :
    exists q : List V, IsSimplePath adj x y q /\ q.length = (pref ++ v :: suff).length := by
  rcases mem_split_list pref u hu_pref with ⟨L0, M, rfl⟩
  have ⟨hh, hl, hw, hnd⟩ := hp
  have hLne_ne : L0 ≠ [] := by intro heq; subst heq; simp at hh; exact hux hh
  rcases list_split_last L0 hLne_ne with ⟨L, l0, rfl⟩
  cases suff with
  | nil =>
      have hl' : (((L ++ [l0]) ++ u :: M) ++ [v]).getLast? = some y := by
        simpa [List.append_assoc] using hl
      rw [getLast?_append_right _ [v] (by simp)] at hl'
      simp at hl'; exact absurd hl' hvy
  | cons s0 suff' =>
      have hLne : (L ++ [l0]).head? = some x := by
        cases L with | nil => simpa using hh | cons _ _ => simpa using hh
      have hSne : (s0 :: suff').getLast? = some y := by
        have hl' : (((L ++ [l0]) ++ u :: M ++ [v]) ++ (s0 :: suff')).getLast? = some y := by
          simpa [List.append_assoc] using hl
        rw [getLast?_append_right _ (s0 :: suff') (by simp)] at hl'
        exact hl'
      have hw' : IsWalk (kelmansAdj adj u v) ((L ++ [l0]) ++ (u :: (M ++ (v :: s0 :: suff')))) := by
        simpa [List.append_assoc] using hw
      have hnd' : IsNodup ((L ++ [l0]) ++ (u :: (M ++ (v :: s0 :: suff')))) := by
        simpa [List.append_assoc] using hnd
      cases hs0 : adj v s0 with
      | false =>
          cases hM : M with
          | nil =>
              subst hM
              have ⟨q, hq, hlen⟩ := lift_u_before_v adj hsymm hloop u v x y huv L [] suff' l0 s0
                hLne hSne hw' hnd' (Or.inl ⟨hs0, Or.inl rfl⟩)
              exact ⟨q, hq, by simpa [List.append_assoc] using hlen⟩
          | cons m_hd m_tl =>
              rcases list_split_last (m_hd :: m_tl) (by simp) with ⟨M', m_last, hMeq⟩
              subst hM
              rw [hMeq] at hw' hnd'
              cases hml : adj v m_last with
              | true =>
                  have ⟨q, hq, hlen⟩ := lift_u_before_v adj hsymm hloop u v x y huv L (M' ++ [m_last]) suff' l0 s0
                    hLne hSne hw' hnd' (Or.inl ⟨hs0, Or.inr ⟨M', m_last, rfl, hml⟩⟩)
                  exact ⟨q, hq, by simpa [hMeq, List.append_assoc] using hlen⟩
              | false =>
                  have ⟨q, hq, hlen⟩ := lift_swap_two_new adj hsymm hloop u v x y huv L M' suff' l0 m_last s0
                    hLne hSne hw' hnd' hml hs0
                  exact ⟨q, hq, by simpa [hMeq, List.append_assoc] using hlen⟩
      | true =>
          cases hM : M with
          | nil =>
              subst hM
              have ⟨_, _, _, _, _, _, hvL, _, hvS, _, _, _⟩ :=
                nodup_5part_decompose (L ++ [l0]) [] (s0 :: suff') u v hnd'
              have hw_Lu := (walk_split_mid (kelmansAdj adj u v) (L ++ [l0]) (v :: s0 :: suff') u hw').1
              have hw_Lu_orig : IsWalk adj ((L ++ [l0]) ++ [u]) := by
                apply walk_no_v_transfer adj u v _ _ hw_Lu
                intro hm
                rcases List.mem_append.mp hm with h1 | h2
                · exact hvL h1
                · have hvu : v = u := by simpa using h2
                  exact huv hvu.symm
              have hw_uvS := (walk_split_mid (kelmansAdj adj u v) (L ++ [l0]) (v :: s0 :: suff') u hw').2
              have huv_orig : adj u v = true := by
                have hk := hw_uvS.1
                unfold kelmansAdj at hk
                have hpu : isPrivU adj u v u = false := by simp [isPrivU, hloop]
                have hpv : isPrivU adj u v v = false := by simp [isPrivU]
                have hvu : v ≠ u := fun e => huv e.symm
                simp [hpv, hpu, huv, hvu] at hk; exact hk
              have hw_S_orig : IsWalk adj (s0 :: suff') := walk_no_v_transfer adj u v _ hvS hw_uvS.2.2
              have hw_all := walk_append adj (L ++ [l0]) (s0 :: suff') u v hw_Lu_orig ⟨hs0, hw_S_orig⟩ huv_orig
              exact ⟨((L ++ [l0]) ++ u :: []) ++ v :: s0 :: suff',
                     ⟨hh, hl, by simpa [List.append_assoc] using hw_all, hnd⟩, rfl⟩
          | cons m_hd m_tl =>
              rcases list_split_last (m_hd :: m_tl) (by simp) with ⟨M', m_last, hMeq⟩
              subst hM
              rw [hMeq] at hw' hnd'
              cases hml : adj v m_last with
              | false =>
                  have ⟨q, hq, hlen⟩ := lift_u_before_v adj hsymm hloop u v x y huv L (M' ++ [m_last]) suff' l0 s0
                    hLne hSne hw' hnd' (Or.inr ⟨hs0, M', m_last, rfl, hml⟩)
                  exact ⟨q, hq, by simpa [hMeq, List.append_assoc] using hlen⟩
              | true =>
                  have ⟨_, _, _, _, _, _, hvL, hvM, hvS, _, _, _⟩ :=
                    nodup_5part_decompose (L ++ [l0]) (M' ++ [m_last]) (s0 :: suff') u v hnd'
                  have hv_not_pref : v ∉ ((L ++ [l0]) ++ (u :: (M' ++ [m_last]))) := by
                    intro hm
                    rcases List.mem_append.mp hm with h1 | h2
                    · exact hvL h1
                    · cases h2 with
                      | head => exact huv rfl
                      | tail _ h3 => exact hvM h3
                  have hw_pv := (walk_split_mid (kelmansAdj adj u v)
                    ((L ++ [l0]) ++ (u :: (M' ++ [m_last]))) (s0 :: suff') v
                    (by simpa [List.append_assoc] using hw')).1
                  have hw_vS := (walk_split_mid (kelmansAdj adj u v)
                    ((L ++ [l0]) ++ (u :: (M' ++ [m_last]))) (s0 :: suff') v
                    (by simpa [List.append_assoc] using hw')).2
                  have hw_p_orig : IsWalk adj ((L ++ [l0]) ++ (u :: (M' ++ [m_last]))) :=
                    walk_no_v_transfer adj u v _ hv_not_pref (walk_of_append_tail _ _ v hw_pv)
                  have hw_S_orig : IsWalk adj (s0 :: suff') := walk_no_v_transfer adj u v _ hvS hw_vS.2
                  have hml_v : adj m_last v = true := by rw [hsymm]; exact hml
                  have hw_all := walk_append adj ((L ++ [l0]) ++ u :: M') (s0 :: suff') m_last v
                    (by simpa [List.append_assoc] using hw_p_orig) ⟨hs0, hw_S_orig⟩ hml_v
                  exact ⟨((L ++ [l0]) ++ u :: (m_hd :: m_tl)) ++ v :: s0 :: suff',
                         ⟨hh, hl, by simpa [hMeq, List.append_assoc] using hw_all, hnd⟩, rfl⟩

/-- Universal 4-case constructive **unit-band** Kelmans simple-path lifting theorem over
arbitrary simple graphs (`uv ∈ E(G)`): every simple `(x, y)`-path `p` in `G[u → v]` lifts to
a simple `(x, y)`-path `q` in `G` with `q.length = p.length ∨ q.length = p.length + 1`
(specifically `q.length = p.length` whenever `v ∉ p`, `u ∈ p`, or both neighbors of `v` on `p`
lie in the same side, and `q.length = p.length + 1` only when `u ∉ p` and `v` traverses one
original edge and one shifted edge, splicing `u` via `uv ∈ E(G)`). -/
theorem kelmans_universal_unit_band_path_lifting :
    forall (V : Type) [DecidableEq V] (adj : V -> V -> Bool),
      (forall a b, adj a b = adj b a) ->
      (forall a, adj a a = false) ->
      forall (u v x y : V) (p : List V),
        Ne u v -> Ne u x -> Ne u y -> Ne v x -> Ne v y ->
        adj u v = true ->
        IsSimplePath (kelmansAdj adj u v) x y p ->
        exists q : List V, IsSimplePath adj x y q /\
          (q.length = p.length \/ q.length = p.length + 1) := by
  intro V _ adj hsymm hloop u v x y p huv hux huy hvx hvy huv_e hp
  rcases dec_split (P := v ∈ p) with hv_mem | hv_mem
  · rcases mem_split_list p v hv_mem with ⟨pref, suff, rfl⟩
    have ⟨hh, hl, hw, hnd⟩ := hp
    have hpref_ne : pref ≠ [] := by intro heq; subst heq; simp at hh; exact hvx hh
    have hsuff_ne : suff ≠ [] := by
      intro heq; subst heq
      rw [getLast?_append_right pref [v] (by simp)] at hl
      simp at hl; exact hvy hl
    rcases dec_split (P := u ∈ (pref ++ v :: suff)) with hu_mem | hu_mem
    · have hu_split : u ∈ pref \/ u ∈ suff := by
        rcases List.mem_append.mp hu_mem with h1 | h2
        · exact Or.inl h1
        · cases h2 with
          | head => exact absurd rfl huv
          | tail _ h3 => exact Or.inr h3
      rcases hu_split with hu_pref | hu_suff
      · have ⟨q, hq, hlen⟩ := lift_when_u_in_pref adj hsymm hloop u v x y huv hux hvy pref suff ⟨hh, hl, hw, hnd⟩ hu_pref
        exact ⟨q, hq, Or.inl hlen⟩
      · have hp_rev := simplePath_reverse (kelmansAdj adj u v) (kelmansAdj_symm adj hsymm u v)
          x y (pref ++ v :: suff) ⟨hh, hl, hw, hnd⟩
        have hrev_eq : (pref ++ v :: suff).reverse = suff.reverse ++ v :: pref.reverse := by
          simp [List.reverse_append, List.append_assoc]
        rw [hrev_eq] at hp_rev
        have hu_srev : u ∈ suff.reverse := List.mem_reverse.mpr hu_suff
        have ⟨q', hq', hlen'⟩ := lift_when_u_in_pref adj hsymm hloop u v y x huv huy hvx
          suff.reverse pref.reverse hp_rev hu_srev
        refine ⟨q'.reverse, simplePath_reverse adj hsymm y x q' hq', Or.inl ?_⟩
        simp only [List.length_reverse, List.length_append, List.length_cons] at hlen' ⊢
        omega
    · rcases list_split_last pref hpref_ne with ⟨P', p_prev, rfl⟩
      cases suff with
      | nil => exact absurd rfl hsuff_ne
      | cons s0 suff' =>
          have ⟨hndP, ⟨hvS, hndS⟩, hPS⟩ := (nodup_append_iff (P' ++ [p_prev]) (v :: s0 :: suff')).mp hnd
          have hvP : v ∉ (P' ++ [p_prev]) := fun hm => hPS v hm (by simp)
          have huP : u ∉ (P' ++ [p_prev]) := fun hm => hu_mem (List.mem_append.mpr (Or.inl hm))
          have huS : u ∉ (s0 :: suff') := fun hm => hu_mem (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem v hm)))
          have hw_Pv := (walk_split_mid (kelmansAdj adj u v) (P' ++ [p_prev]) (s0 :: suff') v hw).1
          have hw_vS := (walk_split_mid (kelmansAdj adj u v) (P' ++ [p_prev]) (s0 :: suff') v hw).2
          have hw_P_orig : IsWalk adj (P' ++ [p_prev]) :=
            walk_no_v_transfer adj u v _ hvP (walk_of_append_tail _ _ v hw_Pv)
          have hw_S_orig : IsWalk adj (s0 :: suff') := walk_no_v_transfer adj u v _ hvS hw_vS.2
          have hpv_k : kelmansAdj adj u v p_prev v = true :=
            (walk_drop_last_edge (kelmansAdj adj u v) P' p_prev v (by simpa [List.append_assoc] using hw_Pv)).2
          have hvp_k : kelmansAdj adj u v v p_prev = true := by rw [kelmansAdj_symm adj hsymm]; exact hpv_k
          have hvs_k : kelmansAdj adj u v v s0 = true := hw_vS.1
          have hP_hd : (P' ++ [p_prev]).head? = some x := by
            cases P' with | nil => simpa using hh | cons _ _ => simpa using hh
          have hS_lt : (s0 :: suff').getLast? = some y := by
            have hl' : (((P' ++ [p_prev]) ++ [v]) ++ (s0 :: suff')).getLast? = some y := by
              simpa [List.append_assoc] using hl
            rw [getLast?_append_right _ (s0 :: suff') (by simp)] at hl'
            exact hl'
          cases hvp : adj v p_prev with
          | true =>
              cases hvs : adj v s0 with
              | true =>
                  have hp_v : adj p_prev v = true := by rw [hsymm]; exact hvp
                  have hw_all := walk_append adj P' (s0 :: suff') p_prev v hw_P_orig ⟨hvs, hw_S_orig⟩ hp_v
                  exact ⟨(P' ++ [p_prev]) ++ v :: s0 :: suff',
                         ⟨hh, hl, by simpa [List.append_assoc] using hw_all, hnd⟩, Or.inl rfl⟩
              | false =>
                  have ⟨hu_s0, _, _⟩ := kelmansAdj_v_new adj hloop u v s0 huv hvs_k hvs
                  have hp_v : adj p_prev v = true := by rw [hsymm]; exact hvp
                  have hvu : adj v u = true := by rw [hsymm]; exact huv_e
                  refine ⟨(P' ++ [p_prev]) ++ (v :: ([] ++ (u :: s0 :: suff'))), ?_, Or.inr ?_⟩
                  · refine ⟨head?_append_left (P' ++ [p_prev]) _ x hP_hd, ?_, ?_, ?_⟩
                    · have h1 := getLast?_append_right ((P' ++ [p_prev]) ++ [v, u]) (s0 :: suff') (by simp)
                      simpa [List.append_assoc] using h1.trans hS_lt
                    · have hw_all := walk_append adj P' (u :: s0 :: suff') p_prev v
                        hw_P_orig ⟨hvu, hu_s0, hw_S_orig⟩ hp_v
                      simpa [List.append_assoc] using hw_all
                    · exact nodup_5part_build (P' ++ [p_prev]) [] (s0 :: suff') v u
                        hndP trivial hndS hvP (by simp) hvS huP (by simp) huS (fun e => huv e.symm)
                        (fun _ _ => by simp) (fun z hz hc => hPS z hz (List.mem_cons_of_mem v hc))
                        (fun _ hm => nomatch hm)
                  · simp [List.length_append]; omega
          | false =>
              cases hvs : adj v s0 with
              | true =>
                  have ⟨hu_p, _, _⟩ := kelmansAdj_v_new adj hloop u v p_prev huv hvp_k hvp
                  have hp_u : adj p_prev u = true := by rw [hsymm]; exact hu_p
                  refine ⟨(P' ++ [p_prev]) ++ (u :: ([] ++ (v :: s0 :: suff'))), ?_, Or.inr ?_⟩
                  · refine ⟨head?_append_left (P' ++ [p_prev]) _ x hP_hd, ?_, ?_, ?_⟩
                    · have h1 := getLast?_append_right ((P' ++ [p_prev]) ++ [u, v]) (s0 :: suff') (by simp)
                      simpa [List.append_assoc] using h1.trans hS_lt
                    · have hw_all := walk_append adj P' (v :: s0 :: suff') p_prev u
                        hw_P_orig ⟨huv_e, hvs, hw_S_orig⟩ hp_u
                      simpa [List.append_assoc] using hw_all
                    · exact nodup_5part_build (P' ++ [p_prev]) [] (s0 :: suff') u v
                        hndP trivial hndS huP (by simp) huS hvP (by simp) hvS huv
                        (fun _ _ => by simp) (fun z hz hc => hPS z hz (List.mem_cons_of_mem v hc))
                        (fun _ hm => nomatch hm)
                  · simp [List.length_append]; omega
              | false =>
                  have ⟨hu_p, _, _⟩ := kelmansAdj_v_new adj hloop u v p_prev huv hvp_k hvp
                  have ⟨hu_s0, _, _⟩ := kelmansAdj_v_new adj hloop u v s0 huv hvs_k hvs
                  have hp_u : adj p_prev u = true := by rw [hsymm]; exact hu_p
                  refine ⟨(P' ++ [p_prev]) ++ u :: s0 :: suff', ?_, Or.inl ?_⟩
                  · refine ⟨head?_append_left (P' ++ [p_prev]) _ x hP_hd, ?_, ?_, ?_⟩
                    · have h1 := getLast?_append_right ((P' ++ [p_prev]) ++ [u]) (s0 :: suff') (by simp)
                      simpa [List.append_assoc] using h1.trans hS_lt
                    · have hw_all := walk_append adj P' (s0 :: suff') p_prev u
                        hw_P_orig ⟨hu_s0, hw_S_orig⟩ hp_u
                      simpa [List.append_assoc] using hw_all
                    · rw [nodup_append_iff]
                      refine ⟨hndP, ⟨huS, hndS⟩, ?_⟩
                      intro z hz hm
                      cases hm with
                      | head => exact huP hz
                      | tail _ hc => exact hPS z hz (List.mem_cons_of_mem v hc)
                  · simp [List.length_append]
  · exact ⟨p, ⟨hp.1, hp.2.1, walk_no_v_transfer adj u v p hv_mem hp.2.2.1, hp.2.2.2⟩, Or.inl rfl⟩

/-- `sol_03`: Universal 4-case constructive Kelmans simple-path lifting theorem over
arbitrary simple graphs (`uv ∈ E(G)`). -/
theorem sol_03_kelmans_universal_path_lifting :
    forall (V : Type) [DecidableEq V] (adj : V -> V -> Bool),
      (forall a b, adj a b = adj b a) ->
      (forall a, adj a a = false) ->
      forall (u v x y : V) (p : List V),
        Ne u v -> Ne u x -> Ne u y -> Ne v x -> Ne v y ->
        adj u v = true ->
        IsSimplePath (kelmansAdj adj u v) x y p ->
        exists q : List V, IsSimplePath adj x y q /\ p.length <= q.length := by
  intro V _ adj hsymm hloop u v x y p huv hux huy hvx hvy huv_e hp
  rcases kelmans_universal_unit_band_path_lifting V adj hsymm hloop u v x y p
    huv hux huy hvx hvy huv_e hp with ⟨q, hq, hlen | hlen⟩
  · exact ⟨q, hq, by omega⟩
  · exact ⟨q, hq, by omega⟩

/-- `sol_04`: Sharpness of `uv ∈ E(G)` via the 6-vertex 2-connected counterexample `G_6`. -/
theorem sol_04_kelmans_nonadjacent_counterexample :
    is2Connected6 g6Adj = true /\
    g6Adj f2 f3 = false /\
    hasSimplePathLen6 g6Adj f0 f1 3 = true /\
    hasSimplePathLen6 g6Adj f0 f1 4 = false /\
    hasSimplePathLen6 g6Adj f0 f1 5 = false /\
    IsSimplePath (kelmansAdj g6Adj f2 f3) f0 f1 [f0, f5, f3, f4, f1] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, trivial⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro h; rcases h with _ | ⟨_, h⟩
    rcases h with _ | ⟨_, h⟩
    rcases h with _ | ⟨_, h⟩
    rcases h with _ | ⟨_, h⟩
    cases h
  · intro h; rcases h with _ | ⟨_, h⟩
    rcases h with _ | ⟨_, h⟩
    rcases h with _ | ⟨_, h⟩
    cases h
  · intro h; rcases h with _ | ⟨_, h⟩
    rcases h with _ | ⟨_, h⟩
    cases h
  · intro h; rcases h with _ | ⟨_, h⟩
    cases h
  · intro h; cases h

end CycleDominationCore
