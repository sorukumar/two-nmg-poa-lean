/-
Copyright 2026 Saurabh Kumar.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import TwoNMG.Defs
import TwoNMG.Basic
import Mathlib.Tactic

/-!
# Resolution of the 2-NMG Tree Conjecture Threshold

Proves Theorems 8 and 9 from `Challenge.lean` (resolving the open question in Section 5 of
De La Haye et al., CIAC 2025, arXiv:2502.06561):
- `tree_conjecture_upper_bound`: For all `n ≥ 3` and `α > (n - 1) / 2`, every Pure NE of 2-NMG
  induces either a star graph or the empty graph (sharp at `n = 5`, where `C_5` is a Pure NE
  for `α = 2 = (5 - 1) / 2`).
- `tree_conjecture_lower_bound`: For every `r ≥ 3`, the 3-hub bipartite-pair construction on
  `n = 3r + 3` agents is a connected non-star Pure NE at `α = r = (n - 3) / 3`.
-/

@[expose] public section

namespace TwoNMG

/-! ### Helper lemmas for Theorem 8 -/

/-- In any Pure NE with `α > 0`, no edge is purchased by both endpoints. -/
private lemma no_double_edge_of_isPureNE {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα : 0 < α) {s : StrategyProfile V} (hNE : IsPureNE α s)
    {a b : V} (hab : b ∈ s a) : a ∉ s b := by
  intro hba
  let s' := Function.update s a ((s a).erase b)
  have hG_eq : createdGraph s' = createdGraph s := by
    ext x y
    simp only [createdGraph]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨hne, Or.inl ?_⟩
        by_cases hxa : x = a
        · subst x; dsimp only [s'] at h1; rw [Function.update_self] at h1
          exact Finset.mem_of_mem_erase h1
        · dsimp only [s'] at h1; rwa [Function.update_of_ne hxa] at h1
      · refine ⟨hne, Or.inr ?_⟩
        by_cases hya : y = a
        · subst y; dsimp only [s'] at h2; rw [Function.update_self] at h2
          exact Finset.mem_of_mem_erase h2
        · dsimp only [s'] at h2; rwa [Function.update_of_ne hya] at h2
    · rintro ⟨hne, h1 | h2⟩
      · refine ⟨hne, ?_⟩
        by_cases hxa : x = a
        · subst x
          by_cases hyb : y = b
          · subst y
            right; dsimp only [s']; rw [Function.update_of_ne hne.symm]; exact hba
          · left; dsimp only [s']; rw [Function.update_self]; exact Finset.mem_erase.mpr ⟨hyb, h1⟩
        · left; dsimp only [s']; rwa [Function.update_of_ne hxa]
      · refine ⟨hne, ?_⟩
        by_cases hya : y = a
        · subst y
          by_cases hxb : x = b
          · subst x
            left; dsimp only [s']; rw [Function.update_of_ne hne]; exact hba
          · right; dsimp only [s']; rw [Function.update_self]; exact Finset.mem_erase.mpr ⟨hxb, h2⟩
        · right; dsimp only [s']; rwa [Function.update_of_ne hya]
  have hcost := hNE.2 a ((s a).erase b) (fun h => hNE.1 a (Finset.mem_of_mem_erase h))
  unfold agentCost at hcost
  change α * ((s a).card : ℝ) + ((Finset.univ \ twoNeighborhood (createdGraph s) a).card : ℝ) ≤
    α * ((s' a).card : ℝ) + ((Finset.univ \ twoNeighborhood (createdGraph s') a).card : ℝ) at hcost
  rw [hG_eq] at hcost
  have hcard : ((s' a).card : ℝ) + 1 = ((s a).card : ℝ) := by
    dsimp only [s']; rw [Function.update_self]
    exact_mod_cast Finset.card_erase_add_one hab
  rw [← hcard] at hcost
  linarith

/-- If `α > (n - 1) / 2`, every agent purchases at most 1 edge in any Pure NE. -/
private lemma card_strategy_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα : ((Fintype.card V : ℝ) - 1) / 2 < α)
    {s : StrategyProfile V} (hNE : IsPureNE α s) (u : V) :
    (s u).card ≤ 1 := by
  by_contra hgt
  have hge2 : (2 : ℝ) ≤ ((s u).card : ℝ) := by exact_mod_cast (by omega : 2 ≤ (s u).card)
  have hcost := hNE.2 u ∅ (Finset.notMem_empty u)
  unfold agentCost at hcost
  simp only [Function.update_self, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add] at hcost
  have hmiss_le : ((Finset.univ \ twoNeighborhood (createdGraph (Function.update s u ∅)) u).card : ℝ) ≤
      (Fintype.card V : ℝ) - 1 := by
    have h1 := card_sdiff_univ (twoNeighborhood (createdGraph (Function.update s u ∅)) u)
    have hpos : 1 ≤ (twoNeighborhood (createdGraph (Function.update s u ∅)) u).card :=
      Finset.card_pos.mpr ⟨u, self_mem_twoNeighborhood _ u⟩
    have hnat : (Finset.univ \ twoNeighborhood (createdGraph (Function.update s u ∅)) u).card + 1 ≤
        Fintype.card V := by omega
    have hr : ((Finset.univ \ twoNeighborhood (createdGraph (Function.update s u ∅)) u).card : ℝ) + 1 ≤
        (Fintype.card V : ℝ) := by exact_mod_cast hnat
    linarith
  have hmiss_nn : (0 : ℝ) ≤ ((Finset.univ \ twoNeighborhood (createdGraph s) u).card : ℝ) :=
    Nat.cast_nonneg _
  have hα_pos : 0 < α := by
    have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
    linarith
  nlinarith

/-- Dropping a single edge `b ∈ s a` loses at least `α` vertices:
`α ≤ |(twoNeighborhood G a) \ (twoNeighborhood G' a)|`, so if `twoNeighborhood G' a`
covers all but at most `k` vertices of `V`, then `α ≤ k`. -/
private lemma alpha_le_missed_after_erase {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} {s : StrategyProfile V} (hNE : IsPureNE α s)
    {a b : V} (hb : b ∈ s a) :
    α ≤ ((Finset.univ \ twoNeighborhood (createdGraph (Function.update s a ((s a).erase b))) a).card : ℝ) := by
  have hcost := hNE.2 a ((s a).erase b) (fun h => hNE.1 a (Finset.mem_of_mem_erase h))
  unfold agentCost at hcost
  simp only [Function.update_self] at hcost
  have hcard : (((s a).erase b).card : ℝ) + 1 = ((s a).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hb
  have hnn : (0 : ℝ) ≤ ((Finset.univ \ twoNeighborhood (createdGraph s) a).card : ℝ) :=
    Nat.cast_nonneg _
  rw [← hcard] at hcost
  linarith

/-- **Theorem 8 (Tree Conjecture Analogue — Upper Bound).** For all `n ≥ 3` and all
`α > (n - 1) / 2`, every Pure NE of 2-NMG induces either a star graph or the empty graph. -/
theorem tree_conjecture_upper_bound_proof {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {α : ℝ} (hα : ((Fintype.card V : ℝ) - 1) / 2 < α)
    {s : StrategyProfile V} (hNE : IsPureNE α s) :
    IsStarGraph (createdGraph s) ∨ IsEmptyGraph (createdGraph s) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hα_gt1 : 1 < α := by
    have hn_r : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hα0 : 0 < α := by linarith
  rcases connected_or_empty_of_isPureNE_proof hα0 hNE with hConn | hEmpty
  · left
    let G := createdGraph s
    have hout1 : ∀ u : V, (s u).card ≤ 1 := card_strategy_le_one hα hNE
        -- Partition V into Img (in-degree ≥ 1) and L (in-degree 0)
    let Img : Finset V := Finset.univ.filter (fun v => ∃ u : V, v ∈ s u)
    let L : Finset V := Finset.univ \ Img
    -- Every v ∈ Img has deg(v) ≥ α
    have hImg_deg : ∀ v ∈ Img, α ≤ ((openNbr G v).card : ℝ) := by
      intro v hv
      simp only [Img, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨u, huv⟩
      have hcl := alpha_add_one_le_closedNbr_of_mem hNE huv
      have hcard := closedNbr_card_eq_openNbr_add_one G v
      have hcard_r : ((closedNbr G v).card : ℝ) = ((openNbr G v).card : ℝ) + 1 := by
        exact_mod_cast hcard
      linarith
    have hImg_deg2 : ∀ v ∈ Img, 2 ≤ (openNbr G v).card := by
      intro v hv
      have h := hImg_deg v hv
      have h1 : (1 : ℝ) < ((openNbr G v).card : ℝ) := lt_of_lt_of_le hα_gt1 h
      have hnat : 1 < (openNbr G v).card := by exact_mod_cast h1
      omega
    -- Every x ∈ L has hasNoIncoming s x, so openNbr G x = s x, |openNbr G x| = 1, and its unique neighbor is in Img!
    have hL_noIn : ∀ x ∈ L, hasNoIncoming s x := by
      intro x hx u hxu
      have hx_not : x ∉ Img := (Finset.mem_sdiff.mp hx).2
      exact hx_not (by simp [Img]; exact ⟨u, hxu⟩)
    have hL_nbr_eq : ∀ x ∈ L, openNbr G x = s x := by
      intro x hx
      ext y
      simp only [mem_openNbr, G, createdGraph]
      constructor
      · rintro ⟨_, h1 | h2⟩
        · exact h1
        · exact absurd h2 (hL_noIn x hx y)
      · intro hy
        exact ⟨fun h => hNE.1 x (h ▸ hy), Or.inl hy⟩
    have hL_deg1 : ∀ x ∈ L, (openNbr G x).card = 1 := by
      intro x hx
      have hle : (openNbr G x).card ≤ 1 := by rw [hL_nbr_eq x hx]; exact hout1 x
      have hpos : 1 ≤ (openNbr G x).card := by
        rcases Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) x with ⟨y, hyx⟩
        rcases hConn x y with ⟨p⟩
        cases p with
        | nil => exact absurd rfl hyx.symm
        | @cons _ w _ hxw _ => exact Finset.card_pos.mpr ⟨w, mem_openNbr.mpr hxw⟩
      omega
    have hL_unique_nbr : ∀ x ∈ L, ∃ c ∈ Img, ∀ y : V, G.Adj x y ↔ y = c := by
      intro x hx
      have hcard1 : (s x).card = 1 := by rw [← hL_nbr_eq x hx]; exact hL_deg1 x hx
      rcases Finset.card_eq_one.mp hcard1 with ⟨c, hsc⟩
      have hc_mem : c ∈ s x := by rw [hsc]; exact Finset.mem_singleton_self c
      have hcImg : c ∈ Img := by simp [Img]; exact ⟨x, hc_mem⟩
      refine ⟨c, hcImg, fun y => ?_⟩
      have hy_iff : G.Adj x y ↔ y ∈ openNbr G x := (mem_openNbr).symm
      rw [hy_iff, hL_nbr_eq x hx, hsc, Finset.mem_singleton]
    -- All vertices in L share the SAME unique neighbor c ∈ Img!
    have hL_same_hub : ∀ x ∈ L, ∀ y ∈ L, ∀ cx cy : V,
        (∀ z, G.Adj x z ↔ z = cx) → (∀ z, G.Adj y z ↔ z = cy) → cx = cy := by
      intro x hx y hy cx cy hcx hcy
      have hN2 : y ∈ twoNeighborhood G x :=
        zero_indegree_dist_le_two_proof hα0 hNE hConn (hL_noIn x hx) (hL_noIn y hy)
      rw [mem_twoNeighborhood] at hN2
      rcases hN2 with rfl | hxy | ⟨w, hxw, hwy⟩
      · have h1 : G.Adj y cy := (hcy cy).mpr rfl
        exact ((hcx cy).mp h1).symm
      · exfalso
        have hy_eq : y = cx := (hcx y).mp hxy
        have hcx_Img : cx ∈ Img := by
          have : cx ∈ s x := by
            rw [← hL_nbr_eq x hx, mem_openNbr]; exact (hcx cx).mpr rfl
          simp [Img]; exact ⟨x, this⟩
        exact (Finset.mem_sdiff.mp hy).2 (hy_eq ▸ hcx_Img)
      · have hw1 : w = cx := (hcx w).mp hxw
        have hw2 : w = cy := (hcy w).mp hwy.symm
        exact hw1.symm.trans hw2
    -- Img is nonempty (since G is connected and n ≥ 3)
    have hImg_ne : Img.Nonempty := by
      have h0 : ∃ a b : V, G.Adj a b := by
        let a : V := Classical.arbitrary V
        rcases Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) a with ⟨b, hba⟩
        rcases hConn a b with ⟨p⟩
        cases p with
        | nil => exact absurd rfl hba.symm
        | @cons _ w _ haw _ => exact ⟨a, w, haw⟩
      rcases h0 with ⟨a, b, ⟨_, h1 | h2⟩⟩
      · exact ⟨b, by simp [Img]; exact ⟨a, h1⟩⟩
      · exact ⟨a, by simp [Img]; exact ⟨b, h2⟩⟩
    -- Pick a designated vertex c₀ ∈ Img such that EVERY x ∈ L connects ONLY to c₀!
    have hex_c0 : ∃ c₀ ∈ Img, ∀ x ∈ L, ∀ y : V, G.Adj x y ↔ y = c₀ := by
      by_cases hLe : L.Nonempty
      · rcases hLe with ⟨x₀, hx₀⟩
        rcases hL_unique_nbr x₀ hx₀ with ⟨c₀, hc₀Img, hc₀⟩
        refine ⟨c₀, hc₀Img, fun x hx y => ?_⟩
        rcases hL_unique_nbr x hx with ⟨cx, _, hcx⟩
        have heq : cx = c₀ := hL_same_hub x hx x₀ hx₀ cx c₀ hcx hc₀
        rw [heq] at hcx
        exact hcx y
      · rw [Finset.not_nonempty_iff_eq_empty] at hLe
        rcases hImg_ne with ⟨c₀, hc₀⟩
        exact ⟨c₀, hc₀, fun x hx => by simp [hLe] at hx⟩
    rcases hex_c0 with ⟨c₀, hc₀Img, hL_adj⟩
    -- Every vertex v ∈ Img.erase c₀ has ALL its neighbors inside Img!
    have hImg_other_nbr_sub : ∀ v ∈ Img.erase c₀, openNbr G v ⊆ Img := by
      intro v hv w hw
      have hvc₀ : v ≠ c₀ := (Finset.mem_erase.mp hv).1
      rw [mem_openNbr] at hw
      by_contra hwNot
      have hwL : w ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwNot⟩
      exact hvc₀ ((hL_adj w hwL v).mp hw.symm)
    -- Double-counting edges inside Img: ∑ v ∈ Img, |openNbr G v ∩ Img| ≤ 2 * |Img|
    have hImg_edge_bound : ∑ v ∈ Img, (openNbr G v ∩ Img).card ≤ 2 * Img.card := by
      have h1 : ∀ v ∈ Img, (openNbr G v ∩ Img).card ≤
          (s v).card + (Img.filter (fun w => v ∈ s w)).card := by
        intro v _
        have hsub : openNbr G v ∩ Img ⊆ s v ∪ Img.filter (fun w => v ∈ s w) := by
          intro w hw
          rw [Finset.mem_inter, mem_openNbr] at hw
          rw [Finset.mem_union, Finset.mem_filter]
          rcases hw.1 with ⟨_, h1 | h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hw.2, h2⟩
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hsum_in : ∑ v ∈ Img, (Img.filter (fun w => v ∈ s w)).card ≤ ∑ w ∈ Img, (s w).card := by
        calc ∑ v ∈ Img, (Img.filter (fun w => v ∈ s w)).card
            = ∑ v ∈ Img, ∑ w ∈ Img, if v ∈ s w then 1 else 0 := by
                refine Finset.sum_congr rfl fun v _ => by simp
          _ = ∑ w ∈ Img, ∑ v ∈ Img, if v ∈ s w then 1 else 0 := Finset.sum_comm
          _ ≤ ∑ w ∈ Img, (s w).card := by
                refine Finset.sum_le_sum fun w _ => ?_
                rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
                exact Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2
      have hsum_out : ∑ v ∈ Img, (s v).card ≤ Img.card := by
        calc ∑ v ∈ Img, (s v).card ≤ ∑ _v ∈ Img, 1 := Finset.sum_le_sum fun v _ => hout1 v
          _ = Img.card := by simp
      calc ∑ v ∈ Img, (openNbr G v ∩ Img).card
          ≤ ∑ v ∈ Img, ((s v).card + (Img.filter (fun w => v ∈ s w)).card) := Finset.sum_le_sum h1
        _ = (∑ v ∈ Img, (s v).card) + (∑ v ∈ Img, (Img.filter (fun w => v ∈ s w)).card) :=
              Finset.sum_add_distrib
        _ ≤ Img.card + Img.card := add_le_add hsum_out (le_trans hsum_in hsum_out)
        _ = 2 * Img.card := by omega
    -- Case 1: Img.card = 1 → G IS A STAR centered at c₀!
    by_cases hk1 : Img.card = 1
    · have hImg_eq : Img = {c₀} := by
        have hsub : ({c₀} : Finset V) ⊆ Img := Finset.singleton_subset_iff.mpr hc₀Img
        exact (Finset.eq_of_subset_of_card_le hsub (by simp [hk1])).symm
      refine ⟨c₀, fun u v => ?_⟩
      constructor
      · intro huv
        by_cases huc : u = c₀
        · exact Or.inl ⟨huc, huv.ne.symm ∘ (huc ▸ ·)⟩
        · have huL : u ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by rw [hImg_eq]; simp [huc]⟩
          exact Or.inr ⟨(hL_adj u huL v).mp huv, huc⟩
      · rintro (⟨huc, hvc⟩ | ⟨hvc, huc⟩)
        · subst u
          have hvL : v ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by rw [hImg_eq]; simp [hvc]⟩
          exact ((hL_adj v hvL c₀).mpr rfl).symm
        · subst v
          have huL : u ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by rw [hImg_eq]; simp [huc]⟩
          exact (hL_adj u huL c₀).mpr rfl
    -- Case 2: Img.card ≥ 2 → derive a contradiction!
    · exfalso
      have hk2 : 2 ≤ Img.card := by
        have hpos : 1 ≤ Img.card := Finset.card_pos.mpr hImg_ne
        omega
      -- First rule out Img.card = 2 (for ALL n ≥ 3!):
      by_cases hk_eq2 : Img.card = 2
      · have hne_er : (Img.erase c₀).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem hc₀Img]; omega
        rcases hne_er with ⟨b, hb⟩
        have hbImg : b ∈ Img := Finset.mem_of_mem_erase hb
        have hdeg_b : 2 ≤ (openNbr G b).card := hImg_deg2 b hbImg
        have hsub_b : openNbr G b ⊆ Img.erase b := by
          intro w hw
          have hwImg := hImg_other_nbr_sub b hb hw
          have hwb : w ≠ b := (mem_openNbr.mp hw).ne.symm
          exact Finset.mem_erase.mpr ⟨hwb, hwImg⟩
        have hle_b : (openNbr G b).card ≤ (Img.erase b).card := Finset.card_le_card hsub_b
        have her_b : (Img.erase b).card = 1 := by rw [Finset.card_erase_of_mem hbImg]; omega
        omega
      -- Now Img.card ≥ 3!
      have hk3 : 3 ≤ Img.card := by omega
      -- Show c₀ has at least 1 neighbor inside Img (by connectivity!)
      have hc₀_deg_Img : 1 ≤ (openNbr G c₀ ∩ Img).card := by
        have hne_er : (Img.erase c₀).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem hc₀Img]; omega
        rcases hne_er with ⟨b, hb⟩
        -- Take a walk from c₀ to b; the last vertex in {c₀} ∪ L before entering Img.erase c₀ must be c₀!
        have hex_edge : ∃ w ∈ Img.erase c₀, G.Adj c₀ w := by
          rcases hConn c₀ b with ⟨p⟩
          suffices h : ∀ {x y : V}, G.Walk x y → (x = c₀ ∨ x ∈ L) → y ∈ Img.erase c₀ →
              ∃ w ∈ Img.erase c₀, G.Adj c₀ w from h p (Or.inl rfl) hb
          intro x y q hx hy
          induction q with
          | nil =>
            rcases hx with hxc | hxL
            · exact absurd hxc (Finset.mem_erase.mp hy).1
            · exact absurd (Finset.mem_of_mem_erase hy) (Finset.mem_sdiff.mp hxL).2
          | @cons a d z had rest ih =>
            rcases hx with hac | haL
            · subst a
              by_cases hdL : d ∈ L
              · exact ih (Or.inr hdL) hy
              · have hdImg : d ∈ Img := by
                  by_contra hnot; exact hdL (Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hnot⟩)
                exact ⟨d, Finset.mem_erase.mpr ⟨had.ne.symm, hdImg⟩, had⟩
            · have hdc : d = c₀ := (hL_adj a haL d).mp had
              exact ih (Or.inl hdc) hy
        rcases hex_edge with ⟨w, hw, hc₀w⟩
        exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨mem_openNbr.mpr hc₀w, Finset.mem_of_mem_erase hw⟩⟩
      -- Subcase 2a: n ≥ 5 → α > 2 → every v ∈ Img has deg(v) ≥ 3 → 1 + 3(k - 1) ≤ 2k → contradiction!
      by_cases hn5 : 5 ≤ Fintype.card V
      · have hα_gt2 : 2 < α := by
          have hn_r : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn5
          linarith
        have hImg_deg3 : ∀ v ∈ Img, 3 ≤ (openNbr G v).card := by
          intro v hv
          have h := hImg_deg v hv
          have h2 : (2 : ℝ) < ((openNbr G v).card : ℝ) := lt_of_lt_of_le hα_gt2 h
          have hnat : 2 < (openNbr G v).card := by exact_mod_cast h2
          omega
        have hlower : 1 + 3 * (Img.card - 1) ≤ ∑ v ∈ Img, (openNbr G v ∩ Img).card := by
          rw [← Finset.add_sum_erase _ _ hc₀Img]
          have hrest : 3 * (Img.erase c₀).card ≤ ∑ v ∈ Img.erase c₀, (openNbr G v ∩ Img).card := by
            calc 3 * (Img.erase c₀).card = ∑ _v ∈ Img.erase c₀, 3 := by simp [mul_comm]
              _ ≤ ∑ v ∈ Img.erase c₀, (openNbr G v ∩ Img).card := by
                    refine Finset.sum_le_sum fun v hv => ?_
                    have heq : openNbr G v ∩ Img = openNbr G v :=
                      Finset.inter_eq_left.mpr (hImg_other_nbr_sub v hv)
                    rw [heq]
                    exact hImg_deg3 v (Finset.mem_of_mem_erase hv)
          rw [Finset.card_erase_of_mem hc₀Img] at hrest
          omega
        omega
      -- Subcase 2b: n = 3 or n = 4!
      · -- First handle Img.card = 3 (covers n = 3, and n = 4 with k = 3):
        -- Any two vertices in Img.erase c₀ must form a triangle with c₀, making the edge between them redundant!
        by_cases hk_eq3 : Img.card = 3
        · have her_card : (Img.erase c₀).card = 2 := by
            rw [Finset.card_erase_of_mem hc₀Img]; omega
          rcases Finset.card_eq_two.mp her_card with ⟨a, b, hab, her_eq⟩
          have ha_er : a ∈ Img.erase c₀ := by rw [her_eq]; simp
          have hb_er : b ∈ Img.erase c₀ := by rw [her_eq]; simp
          have haImg : a ∈ Img := Finset.mem_of_mem_erase ha_er
          have hbImg : b ∈ Img := Finset.mem_of_mem_erase hb_er
          have hac₀ : a ≠ c₀ := (Finset.mem_erase.mp ha_er).1
          have hbc₀ : b ≠ c₀ := (Finset.mem_erase.mp hb_er).1
          have hImg_eq : Img = {c₀, a, b} := by
            have h1 := Finset.insert_erase hc₀Img
            rw [her_eq] at h1; exact h1.symm
          -- Both a and b have deg ≥ 2 and all neighbors in Img, so openNbr G a = {c₀, b} and openNbr G b = {c₀, a}!
          have hnbr_a : openNbr G a = {c₀, b} := by
            have hsub : openNbr G a ⊆ {c₀, b} := by
              intro w hw
              have hwImg := hImg_other_nbr_sub a ha_er hw
              have hwa : w ≠ a := (mem_openNbr.mp hw).ne.symm
              rw [hImg_eq] at hwImg
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwImg ⊢
              tauto
            have hcard_le : ({c₀, b} : Finset V).card ≤ (openNbr G a).card := by
              have := hImg_deg2 a haImg
              have hle2 : ({c₀, b} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            exact Finset.eq_of_subset_of_card_le hsub hcard_le
          have hnbr_b : openNbr G b = {c₀, a} := by
            have hsub : openNbr G b ⊆ {c₀, a} := by
              intro w hw
              have hwImg := hImg_other_nbr_sub b hb_er hw
              have hwb : w ≠ b := (mem_openNbr.mp hw).ne.symm
              rw [hImg_eq] at hwImg
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwImg ⊢
              tauto
            have hcard_le : ({c₀, a} : Finset V).card ≤ (openNbr G b).card := by
              have := hImg_deg2 b hbImg
              have hle2 : ({c₀, a} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            exact Finset.eq_of_subset_of_card_le hsub hcard_le
          -- Thus G.Adj a b, G.Adj a c₀, G.Adj b c₀!
          have hG_ab : G.Adj a b := mem_openNbr.mp (by rw [hnbr_a]; simp)
          have hG_ac : G.Adj a c₀ := mem_openNbr.mp (by rw [hnbr_a]; simp)
          have hG_bc : G.Adj b c₀ := mem_openNbr.mp (by rw [hnbr_b]; simp)
          -- WLOG one of a or b buys {a, b}; dropping it leaves ALL of V in N_2!
          have hdrop_zero : ∀ p q : V, p ≠ c₀ → q ≠ c₀ → p ≠ q →
              openNbr G p = {c₀, q} → openNbr G q = {c₀, p} → q ∈ s p → False := by
            intro p q hpc hqc hpq hnp hnq hqp
            let s' := Function.update s p ((s p).erase q)
            let G' := createdGraph s'
            -- Every vertex in V is STILL in twoNeighborhood G' p!
            have hG'_pc : G'.Adj p c₀ := by
              have hpc_adj : G.Adj p c₀ := mem_openNbr.mp (by rw [hnp]; simp)
              rcases hpc_adj with ⟨hne, h1 | h2⟩
              · refine ⟨hne, Or.inl ?_⟩
                dsimp only [s']; rw [Function.update_self]
                exact Finset.mem_erase.mpr ⟨hqc.symm, h1⟩
              · refine ⟨hne, Or.inr ?_⟩
                dsimp only [s']; rwa [Function.update_of_ne hpc.symm]
            have hG'_cq : G'.Adj c₀ q := by
              have hcq_adj : G.Adj c₀ q := (mem_openNbr.mp (by rw [hnq]; simp)).symm
              exact (createdGraph_update_adj_of_ne s p ((s p).erase q) hpc.symm hpq.symm).mpr hcq_adj
            have hall : twoNeighborhood G' p = Finset.univ := by
              ext z
              simp only [mem_twoNeighborhood, Finset.mem_univ, iff_true]
              by_cases hzp : z = p
              · exact Or.inl hzp
              · by_cases hzc : z = c₀
                · subst z; exact Or.inr (Or.inl hG'_pc)
                · by_cases hzq : z = q
                  · subst z; exact Or.inr (Or.inr ⟨c₀, hG'_pc, hG'_cq⟩)
                  · -- z ∉ {c₀, p, q} = Img, so z ∈ L, so G.Adj z c₀, hence G'.Adj c₀ z!
                    have hzNotImg : z ∉ Img := by
                      rw [hImg_eq]
                      have hImg_pq : ({c₀, a, b} : Finset V) = {c₀, p, q} := by
                        have hsub1 : ({p, q} : Finset V) ⊆ {a, b} := by
                          intro t ht
                          have htc : t ≠ c₀ := by
                            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                            rcases ht with rfl | rfl <;> assumption
                          have htImg : t ∈ Img := by
                            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                            rcases ht with htp | htq
                            · subst t
                              by_contra hpNot
                              have hpL : p ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpNot⟩
                              have := hL_deg1 p hpL
                              rw [hnp, Finset.card_pair hqc.symm] at this; omega
                            · subst t; simp [Img]; exact ⟨p, hqp⟩
                          have hter : t ∈ Img.erase c₀ := Finset.mem_erase.mpr ⟨htc, htImg⟩
                          rwa [her_eq] at hter
                        have heq2 : ({p, q} : Finset V) = {a, b} :=
                          Finset.eq_of_subset_of_card_le hsub1
                            (by rw [Finset.card_pair hpq, Finset.card_pair hab])
                        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
                        have := Finset.ext_iff.mp heq2 t
                        simp only [Finset.mem_insert, Finset.mem_singleton] at this
                        tauto
                      rw [hImg_pq]; simp [hzc, hzp, hzq]
                    have hzL : z ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzNotImg⟩
                    have hG_cz : G.Adj c₀ z := ((hL_adj z hzL c₀).mpr rfl).symm
                    have hG'_cz : G'.Adj c₀ z :=
                      (createdGraph_update_adj_of_ne s p ((s p).erase q) hpc.symm hzp).mpr hG_cz
                    exact Or.inr (Or.inr ⟨c₀, hG'_pc, hG'_cz⟩)
            have hle := alpha_le_missed_after_erase hNE hqp
            change α ≤ ((Finset.univ \ twoNeighborhood G' p).card : ℝ) at hle
            rw [hall] at hle
            simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero] at hle
            linarith
          rcases hG_ab with ⟨_, hba | hab'⟩
          · exact hdrop_zero a b hac₀ hbc₀ hab hnbr_a hnbr_b hba
          · exact hdrop_zero b a hbc₀ hac₀ hab.symm hnbr_b hnbr_a hab'
        -- Remaining case: n = 4 and Img.card = 4 (so L = ∅, α > 3/2, every vertex has deg ≥ 2)!
        · have hle_n : Img.card ≤ Fintype.card V := Finset.card_le_univ Img
          have hn4 : Fintype.card V = 4 := by omega
          have hk4 : Img.card = 4 := by omega
          have hImg_univ : Img = Finset.univ :=
            Finset.eq_univ_of_card Img (by omega)
          have hα_gt15 : (3 : ℝ) / 2 < α := by
            have hn_r : (Fintype.card V : ℝ) = 4 := by exact_mod_cast hn4
            linarith
          -- ∑ deg(v) ≤ 2 * 4 = 8 and every deg(v) ≥ 2 → EVERY vertex has deg(v) = 2!
          have hdeg_all2 : ∀ v : V, (openNbr G v).card = 2 := by
            have hsum_le : ∑ v : V, (openNbr G v).card ≤ 8 := by
              have h1 := hImg_edge_bound
              rw [hImg_univ] at h1
              have h2 : ∀ v : V, openNbr G v ∩ Finset.univ = openNbr G v := fun v => Finset.inter_univ _
              simp_rw [h2] at h1
              simpa [hn4] using h1
            intro v
            have hv2 : 2 ≤ (openNbr G v).card := hImg_deg2 v (by rw [hImg_univ]; exact Finset.mem_univ v)
            by_contra hne2
            have hv3 : 3 ≤ (openNbr G v).card := by omega
            have hrest : 2 * (Finset.univ.erase v).card ≤ ∑ w ∈ Finset.univ.erase v, (openNbr G w).card := by
              calc 2 * (Finset.univ.erase v).card = ∑ _w ∈ Finset.univ.erase v, 2 := by simp [mul_comm]
                _ ≤ ∑ w ∈ Finset.univ.erase v, (openNbr G w).card :=
                      Finset.sum_le_sum fun w _ => hImg_deg2 w (by rw [hImg_univ]; exact Finset.mem_univ w)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum_le
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn4] at hrest
            omega
          -- Pick any a, b with b ∈ s a; let d be the OTHER neighbor of a, and c the 4th vertex!
          have hc₀_ex : ∃ a : V, c₀ ∈ s a := by simp only [Img, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀Img; exact hc₀Img
          rcases hc₀_ex with ⟨a, hca⟩
          have ha_deg : (openNbr G a).card = 2 := hdeg_all2 a
          have hc₀_nbr : c₀ ∈ openNbr G a := mem_openNbr.mpr (createdGraph_adj_of_mem hNE.1 hca)
          have hother_card : ((openNbr G a).erase c₀).card = 1 := by
            rw [Finset.card_erase_of_mem hc₀_nbr, ha_deg]
          rcases Finset.card_eq_one.mp hother_card with ⟨d, hd_eq⟩
          have hd_mem : d ∈ (openNbr G a).erase c₀ := by rw [hd_eq]; exact Finset.mem_singleton_self d
          have hdc₀ : d ≠ c₀ := (Finset.mem_erase.mp hd_mem).1
          have hG_ad : G.Adj a d := mem_openNbr.mp (Finset.mem_of_mem_erase hd_mem)
          have hda : d ≠ a := hG_ad.ne.symm
          have hac₀ : a ≠ c₀ := (createdGraph_adj_of_mem hNE.1 hca).ne
          -- The 4th vertex c outside {a, c₀, d}
          have hrem_card : (Finset.univ \ ({a, c₀, d} : Finset V)).card = 1 := by
            have h3 : ({a, c₀, d} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hdc₀.symm]
              simp [hac₀, hda.symm]
            have htot := card_sdiff_univ ({a, c₀, d} : Finset V)
            omega
          rcases Finset.card_eq_one.mp hrem_card with ⟨c, hc_eq⟩
          have hc_mem : c ∈ Finset.univ \ ({a, c₀, d} : Finset V) := by
            rw [hc_eq]; exact Finset.mem_singleton_self c
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hc_mem
          rcases hc_mem with ⟨hca_ne, hcc₀, hcd⟩
          -- Since deg(c) = 2 and ¬ G.Adj a c (as openNbr G a = {c₀, d}), c MUST be adjacent to d!
          have hnot_ac : ¬ G.Adj a c := by
            intro h
            have hc_in : c ∈ (openNbr G a).erase c₀ := Finset.mem_erase.mpr ⟨hcc₀, mem_openNbr.mpr h⟩
            rw [hd_eq, Finset.mem_singleton] at hc_in
            exact hcd hc_in
          have hnbr_c_sub : openNbr G c ⊆ {c₀, d} := by
            intro w hw
            have hwc : w ≠ c := (mem_openNbr.mp hw).ne.symm
            have hwa : w ≠ a := by rintro rfl; exact hnot_ac (mem_openNbr.mp hw).symm
            have hw_in : w ∈ ({a, c₀, d} : Finset V) := by
              by_contra hnot
              have hw_sdiff : w ∈ Finset.univ \ ({a, c₀, d} : Finset V) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩
              rw [hc_eq, Finset.mem_singleton] at hw_sdiff
              exact hwc hw_sdiff
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢
            tauto
          have hnbr_c_eq : openNbr G c = {c₀, d} :=
            Finset.eq_of_subset_of_card_le hnbr_c_sub
              (by rw [hdeg_all2 c]; exact Finset.card_le_two)
          have hG_dc : G.Adj d c := (mem_openNbr.mp (by rw [hnbr_c_eq]; simp)).symm
          -- Now a drops {a, c₀}: in G', a STILL reaches a, d, c (misses at most {c₀}, i.e., ≤ 1 vertex)!
          let s' := Function.update s a ((s a).erase c₀)
          let G' := createdGraph s'
          have hG'_ad : G'.Adj a d := by
            rcases hG_ad with ⟨hne, h1 | h2⟩
            · refine ⟨hne, Or.inl ?_⟩
              dsimp only [s']; rw [Function.update_self]; exact Finset.mem_erase.mpr ⟨hdc₀, h1⟩
            · refine ⟨hne, Or.inr ?_⟩
              dsimp only [s']; rwa [Function.update_of_ne hda]
          have hG'_dc : G'.Adj d c :=
            (createdGraph_update_adj_of_ne s a ((s a).erase c₀) hda hca_ne).mpr hG_dc
          have hmiss_sub : Finset.univ \ twoNeighborhood G' a ⊆ {c₀} := by
            intro z hz
            rw [Finset.mem_sdiff] at hz
            rw [Finset.mem_singleton]
            by_contra hzc₀
            apply hz.2
            rw [mem_twoNeighborhood]
            by_cases hza : z = a
            · exact Or.inl hza
            · by_cases hzd : z = d
              · subst z; exact Or.inr (Or.inl hG'_ad)
              · have hzc : z = c := by
                  have hz_sdiff : z ∈ Finset.univ \ ({a, c₀, d} : Finset V) := by
                    simp [hza, hzc₀, hzd]
                  rwa [hc_eq, Finset.mem_singleton] at hz_sdiff
                subst z
                exact Or.inr (Or.inr ⟨d, hG'_ad, hG'_dc⟩)
          have hmiss_le1 : (Finset.univ \ twoNeighborhood G' a).card ≤ 1 := by
            calc (Finset.univ \ twoNeighborhood G' a).card
                ≤ ({c₀} : Finset V).card := Finset.card_le_card hmiss_sub
              _ = 1 := Finset.card_singleton c₀
          have hα_le1 := alpha_le_missed_after_erase hNE hca
          have hmiss_r : ((Finset.univ \ twoNeighborhood G' a).card : ℝ) ≤ 1 := by
            exact_mod_cast hmiss_le1
          change α ≤ ((Finset.univ \ twoNeighborhood G' a).card : ℝ) at hα_le1
          linarith
  · exact Or.inr hEmpty

/-! ### 3-Hub Bipartite-Pair Lower Bound Construction (Theorem 9) -/

/-- Vertex type for the 3-hub bipartite-pair construction on `3r + 3` vertices:
3 hubs `Sum.inl i` (`i : Fin 3`) and 3 groups of `r` satellites `Sum.inr (j, k)`. -/
private abbrev ThreeHubV (r : ℕ) := Fin 3 ⊕ (Fin 3 × Fin r)

private lemma card_ThreeHubV (r : ℕ) : Fintype.card (ThreeHubV r) = 3 * r + 3 := by
  simp only [ThreeHubV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Strategy profile: hubs buy `∅`; satellite `(j, k)` buys `{hub j, hub (j + 1)}`. -/
private def threeHubStrat (r : ℕ) : StrategyProfile (ThreeHubV r)
  | Sum.inl _ => ∅
  | Sum.inr (j, _) => {Sum.inl j, Sum.inl (j + 1)}

private lemma threeHub_adj_iff (r : ℕ) (u v : ThreeHubV r) :
    (createdGraph (threeHubStrat r)).Adj u v ↔
      (∃ i j k, u = Sum.inl i ∧ v = Sum.inr (j, k) ∧ (i = j ∨ i = j + 1)) ∨
      (∃ i j k, v = Sum.inl i ∧ u = Sum.inr (j, k) ∧ (i = j ∨ i = j + 1)) := by
  simp only [createdGraph]
  cases u with
  | inl i =>
    cases v with
    | inl i' =>
      constructor
      · rintro ⟨_, h | h⟩ <;> simp [threeHubStrat] at h
      · rintro (⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩) <;> cases h
    | inr jk =>
      rcases jk with ⟨j, k⟩
      constructor
      · rintro ⟨_, h | h⟩
        · simp [threeHubStrat] at h
        · simp only [threeHubStrat, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at h
          exact Or.inl ⟨i, j, k, rfl, rfl, h⟩
      · rintro (⟨i', j', k', hi, hjk, hor⟩ | ⟨_, _, _, h, _, _⟩)
        · have hi' : i = i' := Sum.inl.inj hi
          have hj' : j = j' := (Prod.mk.inj (Sum.inr.inj hjk)).1
          subst hi'; subst hj'
          exact ⟨by simp, Or.inr (by simp [threeHubStrat, hor])⟩
        · cases h
  | inr jk =>
    rcases jk with ⟨j, k⟩
    cases v with
    | inl i =>
      constructor
      · rintro ⟨_, h | h⟩
        · simp only [threeHubStrat, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at h
          exact Or.inr ⟨i, j, k, rfl, rfl, h⟩
        · simp [threeHubStrat] at h
      · rintro (⟨_, _, _, h, _, _⟩ | ⟨i', j', k', hi, hjk, hor⟩)
        · cases h
        · have hi' : i = i' := Sum.inl.inj hi
          have hj' : j = j' := (Prod.mk.inj (Sum.inr.inj hjk)).1
          subst hi'; subst hj'
          exact ⟨by simp, Or.inl (by simp [threeHubStrat, hor])⟩
    | inr jk' =>
      rcases jk' with ⟨j', k'⟩
      constructor
      · rintro ⟨_, h | h⟩ <;> simp [threeHubStrat] at h
      · rintro (⟨_, _, _, h, _, _⟩ | ⟨_, _, _, h, _, _⟩) <;> cases h

/-- **Theorem 9 (Tree Conjecture Analogue — Linear Lower Bound).** For every `r ≥ 3`, there
exists a connected Pure NE on `n = 3r + 3` agents at `α = r = (n - 3) / 3` that is neither a
star graph nor the empty graph. -/
theorem tree_conjecture_lower_bound_proof (r : ℕ) (hr : 3 ≤ r) :
    ∃ s : StrategyProfile (Fin (3 * r + 3)),
      IsPureNE (r : ℝ) s ∧
      (createdGraph s).Connected ∧
      ¬ IsStarGraph (createdGraph s) ∧
      ¬ IsEmptyGraph (createdGraph s) := by
  classical
  let s₀ : StrategyProfile (ThreeHubV r) := threeHubStrat r
  let G := createdGraph s₀
  have hr_pos : 0 < r := by omega
  let k₀ : Fin r := ⟨0, hr_pos⟩
  have hValid : IsValidProfile s₀ := by
    intro u
    cases u with
    | inl i => simp [s₀, threeHubStrat]
    | inr jk => simp [s₀, threeHubStrat]
  -- (1) Connectivity: every vertex reaches hub `Sum.inl 0`
  have hConn : G.Connected := by
    have : Nonempty (ThreeHubV r) := ⟨Sum.inl 0⟩
    have hreach0 : ∀ u : ThreeHubV r, G.Reachable u (Sum.inl 0) := by
      intro u
      cases u with
      | inl i =>
        fin_cases i
        · exact SimpleGraph.Reachable.refl _
        · have h1 : G.Adj (Sum.inl 1) (Sum.inr (0, k₀)) :=
            (threeHub_adj_iff r _ _).mpr (Or.inl ⟨1, 0, k₀, rfl, rfl, Or.inr rfl⟩)
          have h2 : G.Adj (Sum.inr (0, k₀)) (Sum.inl 0) :=
            (threeHub_adj_iff r _ _).mpr (Or.inr ⟨0, 0, k₀, rfl, rfl, Or.inl rfl⟩)
          exact h1.reachable.trans h2.reachable
        · have h1 : G.Adj (Sum.inl 2) (Sum.inr (2, k₀)) :=
            (threeHub_adj_iff r _ _).mpr (Or.inl ⟨2, 2, k₀, rfl, rfl, Or.inl rfl⟩)
          have h2 : G.Adj (Sum.inr (2, k₀)) (Sum.inl 0) :=
            (threeHub_adj_iff r _ _).mpr (Or.inr ⟨0, 2, k₀, rfl, rfl, Or.inr (by decide)⟩)
          exact h1.reachable.trans h2.reachable
      | inr jk =>
        rcases jk with ⟨j, k⟩
        fin_cases j
        · exact ((threeHub_adj_iff r _ _).mpr (Or.inr ⟨0, 0, k, rfl, rfl, Or.inl rfl⟩)).reachable
        · have h1 : G.Adj (Sum.inr (1, k)) (Sum.inl 1) :=
            (threeHub_adj_iff r _ _).mpr (Or.inr ⟨1, 1, k, rfl, rfl, Or.inl rfl⟩)
          have h2 : G.Adj (Sum.inl 1) (Sum.inr (0, k₀)) :=
            (threeHub_adj_iff r _ _).mpr (Or.inl ⟨1, 0, k₀, rfl, rfl, Or.inr rfl⟩)
          have h3 : G.Adj (Sum.inr (0, k₀)) (Sum.inl 0) :=
            (threeHub_adj_iff r _ _).mpr (Or.inr ⟨0, 0, k₀, rfl, rfl, Or.inl rfl⟩)
          exact (h1.reachable.trans h2.reachable).trans h3.reachable
        · exact ((threeHub_adj_iff r _ _).mpr
            (Or.inr ⟨0, 2, k, rfl, rfl, Or.inr (by decide)⟩)).reachable
    exact SimpleGraph.Connected.mk fun u v => (hreach0 u).trans (hreach0 v).symm
  -- (2) Not empty: (Sum.inl 0) is adjacent to (Sum.inr (0, k₀))
  have hNotEmpty : ¬ IsEmptyGraph G := by
    intro hemp
    exact hemp (Sum.inl 0) (Sum.inr (0, k₀))
      ((threeHub_adj_iff r _ _).mpr (Or.inl ⟨0, 0, k₀, rfl, rfl, Or.inl rfl⟩))
  -- (3) Not a star: no vertex is adjacent to all other vertices
  have hNotStar : ¬ IsStarGraph G := by
    rintro ⟨c, hc⟩
    cases c with
    | inl i =>
      -- Hub i is not adjacent to hub i + 1
      have hne : (i + 1 : Fin 3) ≠ i := by fin_cases i <;> decide
      have hadj : G.Adj (Sum.inl i) (Sum.inl (i + 1)) :=
        (hc (Sum.inl i) (Sum.inl (i + 1))).mpr (Or.inl ⟨rfl, fun h => hne (Sum.inl.inj h)⟩)
      rcases (threeHub_adj_iff r _ _).mp hadj with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
    | inr jk =>
      rcases jk with ⟨j, k⟩
      -- Satellite (j, k) is not adjacent to hub j + 2
      have hne : (Sum.inl (j + 2) : ThreeHubV r) ≠ Sum.inr (j, k) := by simp
      have hadj : G.Adj (Sum.inr (j, k)) (Sum.inl (j + 2)) :=
        (hc (Sum.inr (j, k)) (Sum.inl (j + 2))).mpr (Or.inl ⟨rfl, hne⟩)
      rcases (threeHub_adj_iff r _ _).mp hadj with ⟨_, _, _, h, _, _⟩ | ⟨i, j', k', hi, hjk, hcase⟩
      · cases h
      · have hi' : i = j + 2 := (Sum.inl.inj hi).symm
        have hj' : j' = j := (Prod.mk.inj (Sum.inr.inj hjk)).1.symm
        subst i; subst j'
        fin_cases j <;> simp at hcase
  -- (4) Pure Nash Equilibrium at α = r
  have hNE : IsPureNE (r : ℝ) s₀ := by
    refine ⟨hValid, fun u S' huS' => ?_⟩
    cases u with
    | inl i =>
      -- Hub i currently buys ∅ and misses ONLY group (i + 1) (size r), so current cost = r!
      have hcurr_miss : Finset.univ \ twoNeighborhood G (Sum.inl i) ⊆
          Finset.univ.image (fun t : Fin r => (Sum.inr (i + 1, t) : ThreeHubV r)) := by
        intro z hz
        rw [Finset.mem_sdiff, mem_twoNeighborhood] at hz
        cases z with
        | inl i' =>
          exfalso; apply hz.2
          by_cases heq : i' = i
          · exact Or.inl (by rw [heq])
          · -- Every other hub i' shares a satellite group with i
            right; right
            have hex : ∃ j : Fin 3, (i = j ∨ i = j + 1) ∧ (i' = j ∨ i' = j + 1) := by
              fin_cases i <;> fin_cases i' <;> simp_all <;> decide
            rcases hex with ⟨j, h1, h2⟩
            exact ⟨Sum.inr (j, k₀),
              (threeHub_adj_iff r _ _).mpr (Or.inl ⟨i, j, k₀, rfl, rfl, h1⟩),
              (threeHub_adj_iff r _ _).mpr (Or.inr ⟨i', j, k₀, rfl, rfl, h2⟩)⟩
        | inr jk =>
          rcases jk with ⟨j, k⟩
          have hj : j = i + 1 := by
            by_contra hjne
            apply hz.2
            have hor : i = j ∨ i = j + 1 := by
              fin_cases i <;> fin_cases j <;> simp_all
            exact Or.inr (Or.inl ((threeHub_adj_iff r _ _).mpr (Or.inl ⟨i, j, k, rfl, rfl, hor⟩)))
          subst hj
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      have hcurr_card : (Finset.univ \ twoNeighborhood G (Sum.inl i)).card ≤ r := by
        calc (Finset.univ \ twoNeighborhood G (Sum.inl i)).card
            ≤ (Finset.univ.image (fun t : Fin r => (Sum.inr (i + 1, t) : ThreeHubV r))).card :=
                Finset.card_le_card hcurr_miss
          _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
          _ = r := Fintype.card_fin r
      by_cases hS'0 : S' = ∅
      · subst hS'0
        have heq : Function.update s₀ (Sum.inl i) ∅ = s₀ := by
          funext x; by_cases hx : x = Sum.inl i
          · subst hx; simp [s₀, threeHubStrat]
          · simp [Function.update, hx]
        rw [heq]
      · have hS'1 : 1 ≤ S'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS'0)
        unfold agentCost
        simp only [s₀, threeHubStrat, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add,
          Function.update_self]
        have hcurr_r : ((Finset.univ \ twoNeighborhood G (Sum.inl i)).card : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hcurr_card
        have hS'1_r : (1 : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hS'1
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hmiss_nn : (0 : ℝ) ≤ ((Finset.univ \ twoNeighborhood
            (createdGraph (Function.update s₀ (Sum.inl i) S')) (Sum.inl i)).card : ℝ) :=
          Nat.cast_nonneg _
        change ((Finset.univ \ twoNeighborhood G (Sum.inl i)).card : ℝ) ≤ _
        nlinarith
    | inr jk =>
      rcases jk with ⟨j, k⟩
      let u : ThreeHubV r := Sum.inr (j, k)
      -- Satellite u currently buys 2 edges {inl j, inl (j+1)} and misses ONLY hub (j + 2) → cost = 2r + 1!
      have hsu_card : (s₀ u).card = 2 := by
        have hne : (Sum.inl j : ThreeHubV r) ≠ Sum.inl (j + 1) := by
          intro h; have := Sum.inl.inj h; fin_cases j <;> simp at this
        simp [u, s₀, threeHubStrat, Finset.card_pair hne]
      have hcurr_miss : Finset.univ \ twoNeighborhood G u ⊆ {Sum.inl (j + 2)} := by
        intro z hz
        rw [Finset.mem_sdiff, mem_twoNeighborhood] at hz
        rw [Finset.mem_singleton]
        by_contra hne
        apply hz.2
        cases z with
        | inl i =>
          have hor : i = j ∨ i = j + 1 := by
            have hi : i ≠ j + 2 := fun h => hne (by rw [h])
            fin_cases j <;> fin_cases i <;> simp_all
          exact Or.inr (Or.inl ((threeHub_adj_iff r _ _).mpr (Or.inr ⟨i, j, k, rfl, rfl, hor⟩)))
        | inr jk' =>
          rcases jk' with ⟨j', k'⟩
          right; right
          have hex : ∃ i : Fin 3, (i = j ∨ i = j + 1) ∧ (i = j' ∨ i = j' + 1) := by
            fin_cases j <;> fin_cases j' <;> decide
          rcases hex with ⟨i, h1, h2⟩
          exact ⟨Sum.inl i,
            (threeHub_adj_iff r _ _).mpr (Or.inr ⟨i, j, k, rfl, rfl, h1⟩),
            (threeHub_adj_iff r _ _).mpr (Or.inl ⟨i, j', k', rfl, rfl, h2⟩)⟩
      have hcurr_miss_card : (Finset.univ \ twoNeighborhood G u).card ≤ 1 :=
        le_trans (Finset.card_le_card hcurr_miss) (by simp)
      -- Now evaluate deviation S' of satellite u (noting u has NO incoming edges!)
      let s' := Function.update s₀ u S'
      let G' := createdGraph s'
      have hu_noIn : ∀ v : ThreeHubV r, u ∉ s₀ v := by
        intro v; cases v with
        | inl _ => simp [s₀, threeHubStrat]
        | inr _ => simp [u, s₀, threeHubStrat]
      have hG'_u_adj : ∀ v : ThreeHubV r, G'.Adj u v ↔ v ∈ S' := by
        intro v
        simp only [G', createdGraph]
        constructor
        · rintro ⟨huv, h1 | h2⟩
          · dsimp only [s'] at h1; rwa [Function.update_self] at h1
          · dsimp only [s'] at h2; rw [Function.update_of_ne huv.symm] at h2
            exact absurd h2 (hu_noIn v)
        · intro hv
          refine ⟨fun h => huS' (by change u ∈ S'; rwa [h]), Or.inl ?_⟩
          dsimp only [s']; rwa [Function.update_self]
      have hcurr_le : agentCost (r : ℝ) s₀ u ≤ 2 * (r : ℝ) + 1 := by
        unfold agentCost
        rw [hsu_card]
        have hm : ((Finset.univ \ twoNeighborhood G u).card : ℝ) ≤ 1 := by
          exact_mod_cast hcurr_miss_card
        change (r : ℝ) * (2 : ℕ) + ((Finset.univ \ twoNeighborhood G u).card : ℝ) ≤ 2 * (r : ℝ) + 1
        push_cast; linarith
      suffices hdev : 2 * (r : ℝ) + 1 ≤ agentCost (r : ℝ) s' u from le_trans hcurr_le hdev
      unfold agentCost
      have hs'_u : s' u = S' := by simp [s']
      rw [hs'_u]
      change 2 * (r : ℝ) + 1 ≤ (r : ℝ) * (S'.card : ℝ) +
        ((Finset.univ \ twoNeighborhood G' u).card : ℝ)
      have hr_r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      -- Split on S'.card = 0, 1, 2, or ≥ 3
      by_cases hc3 : 3 ≤ S'.card
      · have hc3_r : (3 : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hc3
        have hnn : (0 : ℝ) ≤ ((Finset.univ \ twoNeighborhood G' u).card : ℝ) := Nat.cast_nonneg _
        nlinarith
      · by_cases hc0 : S'.card = 0
        · have hS'e : S' = ∅ := Finset.card_eq_zero.mp hc0
          have hN2_eq : twoNeighborhood G' u = {u} := by
            ext z
            simp only [mem_twoNeighborhood, Finset.mem_singleton]
            constructor
            · rintro (rfl | hadj | ⟨w, huw, _⟩)
              · rfl
              · exact absurd ((hG'_u_adj z).mp hadj) (by simp [hS'e])
              · exact absurd ((hG'_u_adj w).mp huw) (by simp [hS'e])
            · rintro rfl; exact Or.inl rfl
          have htot := card_sdiff_univ (twoNeighborhood G' u)
          rw [hN2_eq, Finset.card_singleton, card_ThreeHubV] at htot
          rw [hN2_eq]
          have hmiss : (Finset.univ \ ({u} : Finset (ThreeHubV r))).card = 3 * r + 2 := by omega
          rw [hc0, hmiss]
          push_cast; linarith
        · by_cases hc1 : S'.card = 1
          · -- |S'| = 1: say S' = {v}; |twoNeighborhood G' u| ≤ 2r + 2, so missed ≥ r + 1!
            rcases Finset.card_eq_one.mp hc1 with ⟨v, hv_eq⟩
            have hvu : v ≠ u := by intro h; change u ∉ S' at huS'; rw [hv_eq, h] at huS'; simp at huS'
            have hN2_sub : twoNeighborhood G' u ⊆ insert u (closedNbr G v) := by
              intro z hz
              rw [mem_twoNeighborhood] at hz
              rw [Finset.mem_insert, mem_closedNbr]
              rcases hz with rfl | huv | ⟨w, huw, hwz⟩
              · exact Or.inl rfl
              · have hzv : z = v := by
                  have := (hG'_u_adj z).mp huv; rwa [hv_eq, Finset.mem_singleton] at this
                exact Or.inr (Or.inl hzv)
              · have hwv : w = v := by
                  have := (hG'_u_adj w).mp huw; rwa [hv_eq, Finset.mem_singleton] at this
                subst hwv
                by_cases hzu : z = u
                · exact Or.inl hzu
                · exact Or.inr (Or.inr ((createdGraph_update_adj_of_ne s₀ u S' hvu hzu).mp hwz))
            -- Degree of any vertex v in G is at most 2r
            have hdeg_le : (openNbr G v).card ≤ 2 * r := by
              cases v with
              | inl i =>
                have hsub : openNbr G (Sum.inl i) ⊆
                    (Finset.univ.image (fun t : Fin r => (Sum.inr (i, t) : ThreeHubV r))) ∪
                    (Finset.univ.image (fun t : Fin r => (Sum.inr (i - 1, t) : ThreeHubV r))) := by
                  intro z hz
                  rw [mem_openNbr, threeHub_adj_iff] at hz
                  rcases hz with ⟨i', j', k', hi, rfl, hor⟩ | ⟨_, _, _, _, h, _⟩
                  · have hi' : i = i' := Sum.inl.inj hi; subst hi'
                    rw [Finset.mem_union]
                    rcases hor with rfl | rfl
                    · exact Or.inl (Finset.mem_image.mpr ⟨k', Finset.mem_univ k', rfl⟩)
                    · right
                      refine Finset.mem_image.mpr ⟨k', Finset.mem_univ k', ?_⟩
                      congr 2; exact add_sub_cancel_right j' 1
                  · cases h
                calc (openNbr G (Sum.inl i)).card
                    ≤ _ := Finset.card_le_card hsub
                  _ ≤ _ + _ := Finset.card_union_le _ _
                  _ ≤ r + r := by
                        have h1 : (Finset.univ.image (fun t : Fin r => (Sum.inr (i, t) : ThreeHubV r))).card ≤ r := by
                          simpa using Finset.card_image_le (f := fun t : Fin r => (Sum.inr (i, t) : ThreeHubV r)) (s := Finset.univ)
                        have h2 : (Finset.univ.image (fun t : Fin r => (Sum.inr (i - 1, t) : ThreeHubV r))).card ≤ r := by
                          simpa using Finset.card_image_le (f := fun t : Fin r => (Sum.inr (i - 1, t) : ThreeHubV r)) (s := Finset.univ)
                        omega
                  _ = 2 * r := by omega
              | inr jk' =>
                rcases jk' with ⟨j', k'⟩
                have hsub : openNbr G (Sum.inr (j', k')) ⊆ {Sum.inl j', Sum.inl (j' + 1)} := by
                  intro z hz
                  rw [mem_openNbr, threeHub_adj_iff] at hz
                  rcases hz with ⟨_, _, _, h, _, _⟩ | ⟨i', j'', k'', rfl, hjk, hor⟩
                  · cases h
                  · have hj'' : j'' = j' := (Prod.mk.inj (Sum.inr.inj hjk)).1.symm; subst hj''
                    simp [hor]
                have hle2 : (openNbr G (Sum.inr (j', k'))).card ≤ 2 :=
                  le_trans (Finset.card_le_card hsub) Finset.card_le_two
                omega
            have hN2_le : (twoNeighborhood G' u).card ≤ 2 * r + 2 := by
              calc (twoNeighborhood G' u).card
                  ≤ (insert u (closedNbr G v)).card := Finset.card_le_card hN2_sub
                _ ≤ (closedNbr G v).card + 1 := Finset.card_insert_le _ _
                _ = (openNbr G v).card + 2 := by rw [closedNbr_card_eq_openNbr_add_one]
                _ ≤ 2 * r + 2 := by omega
            have htot := card_sdiff_univ (twoNeighborhood G' u)
            rw [card_ThreeHubV] at htot
            have hmiss_ge : r + 1 ≤ (Finset.univ \ twoNeighborhood G' u).card := by omega
            have hmiss_r : (r : ℝ) + 1 ≤ ((Finset.univ \ twoNeighborhood G' u).card : ℝ) := by
              exact_mod_cast hmiss_ge
            rw [hc1]
            push_cast; linarith
          · -- |S'| = 2: show there is at least 1 uncovered vertex!
            have hc2 : S'.card = 2 := by omega
            rcases Finset.card_eq_two.mp hc2 with ⟨v₁, v₂, hv12, hv_eq⟩
            have hv1u : v₁ ≠ u := by intro h; change u ∉ S' at huS'; rw [hv_eq, h] at huS'; simp at huS'
            have hv2u : v₂ ≠ u := by intro h; change u ∉ S' at huS'; rw [hv_eq, h] at huS'; simp at huS'
            have hN2_sub : twoNeighborhood G' u ⊆ insert u (closedNbr G v₁ ∪ closedNbr G v₂) := by
              intro z hz
              rw [mem_twoNeighborhood] at hz
              rw [Finset.mem_insert, Finset.mem_union, mem_closedNbr, mem_closedNbr]
              rcases hz with rfl | huz | ⟨w, huw, hwz⟩
              · exact Or.inl rfl
              · have hz12 : z = v₁ ∨ z = v₂ := by
                  have := (hG'_u_adj z).mp huz
                  simpa [hv_eq] using this
                rcases hz12 with rfl | rfl
                · exact Or.inr (Or.inl (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inl rfl))
              · have hw12 : w = v₁ ∨ w = v₂ := by
                  have := (hG'_u_adj w).mp huw
                  simpa [hv_eq] using this
                by_cases hzu : z = u
                · exact Or.inl hzu
                · rcases hw12 with rfl | rfl
                  · exact Or.inr (Or.inl (Or.inr ((createdGraph_update_adj_of_ne s₀ u S' hv1u hzu).mp hwz)))
                  · exact Or.inr (Or.inr (Or.inr ((createdGraph_update_adj_of_ne s₀ u S' hv2u hzu).mp hwz)))
            -- Actually handle two satellites cleanly using 3r ≥ 9 > 3!
            have hmiss_pos : 1 ≤ (Finset.univ \ twoNeighborhood G' u).card := by
              -- Direct proof of ∃ z ∉ insert u (closedNbr G v₁ ∪ closedNbr G v₂) for all 4 cases:
              have hex_z : ∃ z : ThreeHubV r, z ∉ insert u (closedNbr G v₁ ∪ closedNbr G v₂) := by
                have hhub_sat : ∀ (i : Fin 3) (s_v : Fin 3 × Fin r),
                    ∃ z : ThreeHubV r, z ∉ insert u (closedNbr G (Sum.inl i) ∪ closedNbr G (Sum.inr s_v)) := by
                  intro i s_v
                  have hex_t : ∃ t : Fin r, t ≠ k ∧ t ≠ s_v.2 := by
                    have hlt : ({k, s_v.2} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
                      have h1 : ({k, s_v.2} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
                      rw [Finset.card_univ, Fintype.card_fin]; omega
                    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨t, _, ht⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
                    exact ⟨t, ht.1, ht.2⟩
                  rcases hex_t with ⟨t, htk, htsv⟩
                  refine ⟨Sum.inr (i + 1, t), ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_union, mem_closedNbr, not_or]
                  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
                  · intro h; exact htk (Prod.mk.inj (Sum.inr.inj h)).2
                  · simp
                  · intro hadj
                    rcases (threeHub_adj_iff r _ _).mp hadj with ⟨i', j', _, hi, hjk, hor⟩ | ⟨_, _, _, _, h, _⟩
                    · have hi' : i = i' := Sum.inl.inj hi
                      have hj' : i + 1 = j' := (Prod.mk.inj (Sum.inr.inj hjk)).1
                      subst hi'; subst hj'
                      fin_cases i <;> simp at hor
                    · cases h
                  · intro h; exact htsv (Prod.mk.inj (Sum.inr.inj h)).2
                  · intro hadj
                    rcases (threeHub_adj_iff r _ _).mp hadj with ⟨_, _, _, h, _, _⟩ | ⟨_, _, _, h, _, _⟩ <;> cases h
                cases v₁ with
                | inl i₁ =>
                  cases v₂ with
                  | inl i₂ =>
                    have hex_i3 : ∃ i₃ : Fin 3, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
                      fin_cases i₁ <;> fin_cases i₂ <;> decide
                    rcases hex_i3 with ⟨i₃, h1, h2⟩
                    refine ⟨Sum.inl i₃, ?_⟩
                    simp only [Finset.mem_insert, Finset.mem_union, mem_closedNbr, not_or]
                    refine ⟨by simp [u], ⟨by simp [h1], ?_⟩, ⟨by simp [h2], ?_⟩⟩
                    · intro hadj
                      rcases (threeHub_adj_iff r _ _).mp hadj with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
                    · intro hadj
                      rcases (threeHub_adj_iff r _ _).mp hadj with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
                  | inr s₂ => exact hhub_sat i₁ s₂
                | inr s₁ =>
                  cases v₂ with
                  | inl i₂ =>
                    rcases hhub_sat i₂ s₁ with ⟨z, hz⟩
                    refine ⟨z, fun h => hz ?_⟩
                    simp only [Finset.mem_insert, Finset.mem_union] at h ⊢
                    tauto
                  | inr s₂ =>
                    -- 3r ≥ 9 satellites total, so ∃ s₃ ∉ {(j, k), s₁, s₂}!
                    have hlt : ({(j, k), s₁, s₂} : Finset (Fin 3 × Fin r)).card <
                        (Finset.univ : Finset (Fin 3 × Fin r)).card := by
                      have h1 : ({(j, k), s₁, s₂} : Finset (Fin 3 × Fin r)).card ≤ 3 :=
                        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
                      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
                      omega
                    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨s₃, _, hs₃⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs₃
                    refine ⟨Sum.inr s₃, ?_⟩
                    simp only [Finset.mem_insert, Finset.mem_union, mem_closedNbr, not_or]
                    refine ⟨by simp [u, hs₃.1], ⟨by simp [hs₃.2.1], ?_⟩, ⟨by simp [hs₃.2.2], ?_⟩⟩
                    · intro hadj
                      rcases (threeHub_adj_iff r _ _).mp hadj with ⟨_, _, _, h, _, _⟩ | ⟨_, _, _, h, _, _⟩ <;> cases h
                    · intro hadj
                      rcases (threeHub_adj_iff r _ _).mp hadj with ⟨_, _, _, h, _, _⟩ | ⟨_, _, _, h, _, _⟩ <;> cases h
              rcases hex_z with ⟨z, hz⟩
              exact Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => hz (hN2_sub h)⟩⟩
            have hmiss_r : (1 : ℝ) ≤ ((Finset.univ \ twoNeighborhood G' u).card : ℝ) := by
              exact_mod_cast hmiss_pos
            rw [hc2]
            push_cast; linarith
  -- Transport across `e : ThreeHubV r ≃ Fin (3 * r + 3)`
  let e : ThreeHubV r ≃ Fin (3 * r + 3) :=
    (Fintype.equivFin (ThreeHubV r)).trans (finCongr (card_ThreeHubV r))
  exact ⟨mapProfile e s₀, mapProfile_isPureNE e hNE, mapProfile_connected e hConn,
    mapProfile_not_isStar e hNotStar, mapProfile_not_isEmpty e hNotEmpty⟩

end TwoNMG
