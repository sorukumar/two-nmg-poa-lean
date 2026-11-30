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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Matching $O(\sqrt{n \log n})$ Upper Bound for Diameter-2 Pure Nash Equilibria

Proves Theorem 7 from `Challenge.lean` (`diam2_poa_upper_bound`):
Every diameter-2 Pure NE of 2-NMG on `n ≥ 2` agents satisfies
`∑ u, |s u| ≤ 3 n √(n (1 + ln n))` and `socialCost α s ≤ 6 √(n (1 + ln n)) · α (n - 1)`.
-/

@[expose] public section

namespace TwoNMG

/-- Case 1 bound: for any vertex `w` in a diameter-2 Pure NE, every agent outside `closedNbr G w`
buys at most `deg(w) + 1` edges, yielding `∑ |s u| ≤ 2 n (deg(w) + 1)`. -/
private lemma diam2_sum_outdeg_le_two_mul_deg {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα : 0 < α) {s : StrategyProfile V}
    (hNE : IsPureNE α s) (hDiam : HasDiamLeTwo (createdGraph s)) (w : V) :
    (∑ u : V, ((s u).card : ℝ)) ≤
      2 * (Fintype.card V : ℝ) * (((openNbr (createdGraph s) w).card : ℝ) + 1) := by
  classical
  let G := createdGraph s
  let C : Finset V := closedNbr G w
  have hC_card : C.card = (openNbr G w).card + 1 := closedNbr_card_eq_openNbr_add_one G w
  -- Every u ∉ C can deviate to C and still cover all of V
  have hout : ∀ u : V, u ∉ C → (s u).card ≤ C.card := by
    intro u huC
    let s' := Function.update s u C
    let G' := createdGraph s'
    have hcov : twoNeighborhood G' u = Finset.univ := by
      ext v
      simp only [mem_twoNeighborhood, Finset.mem_univ, iff_true]
      by_cases hvu : v = u
      · exact Or.inl hvu
      · by_cases hvC : v ∈ C
        · exact Or.inr (Or.inl ⟨Ne.symm hvu, Or.inl (by simp [s', hvC])⟩)
        · have hvN2 : v ∈ twoNeighborhood G w := by rw [hDiam w]; exact Finset.mem_univ v
          rw [mem_twoNeighborhood] at hvN2
          rcases hvN2 with rfl | hwv | ⟨z, hwz, hzv⟩
          · exact absurd (self_mem_closedNbr G v) hvC
          · exact absurd (mem_closedNbr.mpr (Or.inr hwv)) hvC
          · have hzC : z ∈ C := mem_closedNbr.mpr (Or.inr hwz)
            have hzu : z ≠ u := fun h => huC (h ▸ hzC)
            have hG'zv : G'.Adj z v := (createdGraph_update_adj_of_ne s u C hzu hvu).mpr hzv
            exact Or.inr (Or.inr ⟨z, ⟨hzu.symm, Or.inl (by simp [s', hzC])⟩, hG'zv⟩)
    have hcost := hNE.2 u C huC
    unfold agentCost at hcost
    rw [hDiam u] at hcost
    simp only [Function.update_self] at hcost
    change α * ((s u).card : ℝ) + ((Finset.univ \ Finset.univ).card : ℝ) ≤
      α * (C.card : ℝ) + ((Finset.univ \ twoNeighborhood G' u).card : ℝ) at hcost
    rw [hcov] at hcost
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero] at hcost
    have hle_r : ((s u).card : ℝ) ≤ (C.card : ℝ) := by nlinarith
    exact_mod_cast hle_r
  have hin : ∀ u : V, (s u).card ≤ Fintype.card V := fun u => Finset.card_le_univ (s u)
  -- Split sum over C and univ \ C
  have hnat : ∑ u : V, (s u).card ≤ 2 * Fintype.card V * C.card := by
    have hsplit : ∑ u : V, (s u).card =
        (∑ u ∈ C, (s u).card) + (∑ u ∈ Finset.univ \ C, (s u).card) := by
      have h := (Finset.sum_sdiff (Finset.subset_univ C) (f := fun u : V => (s u).card)).symm
      linarith
    rw [hsplit]
    have h1 : ∑ u ∈ C, (s u).card ≤ C.card * Fintype.card V := by
      calc ∑ u ∈ C, (s u).card
          ≤ ∑ _u ∈ C, Fintype.card V := Finset.sum_le_sum fun u _ => hin u
        _ = C.card * Fintype.card V := by simp
    have h2 : ∑ u ∈ Finset.univ \ C, (s u).card ≤ (Finset.univ \ C).card * C.card := by
      calc ∑ u ∈ Finset.univ \ C, (s u).card
          ≤ ∑ _u ∈ Finset.univ \ C, C.card :=
              Finset.sum_le_sum fun u hu => hout u (Finset.mem_sdiff.mp hu).2
        _ = (Finset.univ \ C).card * C.card := by simp
    have h3 : (Finset.univ \ C).card ≤ Fintype.card V := Finset.card_le_univ _
    nlinarith
  have hcast : ((∑ u : V, (s u).card : ℕ) : ℝ) ≤ ((2 * Fintype.card V * C.card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast [hC_card] at hcast
  linarith

/-- Elementary finite greedy dominating set bound for `U = univ.erase u` in `G`:
if every `v ∈ U` has `deg_G(v) ≥ δ ≥ 1`, then for every `k : ℕ`, there exists `D ⊆ U`
with `|D| ≤ k` leaving at most `n * exp(-k * δ / n)` vertices of `U` undominated. -/
private lemma exists_greedy_partial_domset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) (δ : ℕ) (hδ : ∀ v : V, δ ≤ (openNbr G v).card) :
    let U : Finset V := Finset.univ.erase u
    let cov : V → Finset V := fun x => (closedNbr G x).erase u
    ∀ k : ℕ, ∃ D : Finset V, D ⊆ U ∧ D.card ≤ k ∧
      ((U \ D.biUnion cov).card : ℝ) ≤
        (Fintype.card V : ℝ) * Real.exp (-(k : ℝ) * (δ : ℝ) / (Fintype.card V : ℝ)) := by
  classical
  intro U cov k
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Fintype.card_pos_iff.mpr ⟨u⟩
    exact_mod_cast this
  induction k with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, le_rfl, ?_⟩
    simp only [Finset.biUnion_empty, Finset.sdiff_empty, Nat.cast_zero, neg_zero, zero_mul,
      zero_div, Real.exp_zero, mul_one]
    exact_mod_cast Finset.card_le_univ U
  | succ k ih =>
    rcases ih with ⟨D, hDU, hDcard, hRbound⟩
    let R : Finset V := U \ D.biUnion cov
    by_cases hR : R = ∅
    · refine ⟨D, hDU, Nat.le_succ_of_le hDcard, ?_⟩
      change ((R.card : ℕ) : ℝ) ≤ _
      rw [hR, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
      have hUne : U.Nonempty := hRne.mono Finset.sdiff_subset
      -- Double counting: ∑ x ∈ U, |cov x ∩ R| ≥ |R| * δ
      have hdouble : R.card * δ ≤ ∑ x ∈ U, (cov x ∩ R).card := by
        have hswap : ∑ x ∈ U, (cov x ∩ R).card = ∑ v ∈ R, (cov v).card := by
          calc ∑ x ∈ U, (cov x ∩ R).card
              = ∑ x ∈ U, ∑ v ∈ R, if v ∈ cov x then 1 else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.inter_comm, Finset.card_eq_sum_ones, ← Finset.sum_filter]
                  have heq : R.filter (fun v => v ∈ cov x) = R ∩ cov x := by ext v; simp
                  rw [heq]
            _ = ∑ v ∈ R, ∑ x ∈ U, if v ∈ cov x then 1 else 0 := Finset.sum_comm
            _ = ∑ v ∈ R, (cov v).card := by
                  refine Finset.sum_congr rfl fun v hv => ?_
                  have hvu : v ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1
                  have heq : U.filter (fun x => v ∈ cov x) = cov v := by
                    ext x
                    simp only [U, cov, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                      and_true, mem_closedNbr]
                    constructor
                    · rintro ⟨hxu, _, rfl | hxv⟩
                      · exact ⟨hxu, Or.inl rfl⟩
                      · exact ⟨hxu, Or.inr hxv.symm⟩
                    · rintro ⟨hxu, rfl | hvx⟩
                      · exact ⟨hxu, hvu, Or.inl rfl⟩
                      · exact ⟨hxu, hvu, Or.inr hvx.symm⟩
                  rw [← Finset.sum_filter, heq, Finset.card_eq_sum_ones]
        rw [hswap]
        calc R.card * δ = ∑ _v ∈ R, δ := by simp
          _ ≤ ∑ v ∈ R, (cov v).card := by
                refine Finset.sum_le_sum fun v _ => ?_
                have h1 := hδ v
                have h2 := closedNbr_card_eq_openNbr_add_one G v
                have h3 : (closedNbr G v).card - 1 ≤ ((closedNbr G v).erase u).card :=
                  Finset.pred_card_le_card_erase
                change δ ≤ ((closedNbr G v).erase u).card
                omega
      -- Pick z ∈ U maximizing |cov z ∩ R|
      rcases Finset.exists_max_image U (fun x => (cov x ∩ R).card) hUne with ⟨z, hzU, hzmax⟩
      have hz_cover : R.card * δ ≤ n * (cov z ∩ R).card := by
        have hsum_le : ∑ x ∈ U, (cov x ∩ R).card ≤ U.card * (cov z ∩ R).card := by
          calc ∑ x ∈ U, (cov x ∩ R).card
              ≤ ∑ _x ∈ U, (cov z ∩ R).card := Finset.sum_le_sum hzmax
            _ = U.card * (cov z ∩ R).card := by simp
        have hUle : U.card ≤ n := Finset.card_le_univ U
        nlinarith
      refine ⟨insert z D, Finset.insert_subset hzU hDU,
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hDcard 1), ?_⟩
      -- New uncovered set is R \ cov z
      have hnew_eq : U \ (insert z D).biUnion cov = R \ cov z := by
        ext v
        simp only [R, Finset.mem_sdiff, Finset.biUnion_insert, Finset.mem_union, not_or]
        tauto
      rw [hnew_eq]
      have hsplit : (R \ cov z).card + (cov z ∩ R).card = R.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter R (cov z)
      have hsplit_r : ((R \ cov z).card : ℝ) + ((cov z ∩ R).card : ℝ) = (R.card : ℝ) := by
        exact_mod_cast hsplit
      have hz_r : (R.card : ℝ) * (δ : ℝ) ≤ (n : ℝ) * ((cov z ∩ R).card : ℝ) := by
        exact_mod_cast hz_cover
      have hstep : ((R \ cov z).card : ℝ) ≤ (R.card : ℝ) * (1 - (δ : ℝ) / (n : ℝ)) := by
        have hdiv : (R.card : ℝ) * ((δ : ℝ) / (n : ℝ)) ≤ ((cov z ∩ R).card : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ hn_pos]
          linarith
        linarith
      have hexp : 1 - (δ : ℝ) / (n : ℝ) ≤ Real.exp (-(δ : ℝ) / (n : ℝ)) := by
        have h := Real.add_one_le_exp (-(δ : ℝ) / (n : ℝ))
        rw [neg_div] at h ⊢
        linarith
      have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
      have hexp_nn : (0 : ℝ) ≤ Real.exp (-(δ : ℝ) / (n : ℝ)) := (Real.exp_pos _).le
      calc ((R \ cov z).card : ℝ)
          ≤ (R.card : ℝ) * (1 - (δ : ℝ) / (n : ℝ)) := hstep
        _ ≤ (R.card : ℝ) * Real.exp (-(δ : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hexp hRnn
        _ ≤ ((n : ℝ) * Real.exp (-(k : ℝ) * (δ : ℝ) / (n : ℝ))) * Real.exp (-(δ : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hRbound hexp_nn
        _ = (n : ℝ) * Real.exp (-((k + 1 : ℕ) : ℝ) * (δ : ℝ) / (n : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]
              congr 2
              push_cast
              ring

/-- Case 2 bound: if minimum degree is `δ ≥ 1`, then in any diameter-2 Pure NE,
`∑ |s u| ≤ n² (1 + ln δ) / δ + n`. -/
private lemma diam2_sum_outdeg_le_greedy {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα : 0 < α) {s : StrategyProfile V}
    (hNE : IsPureNE α s) (hDiam : HasDiamLeTwo (createdGraph s))
    (δ : ℕ) (hδ_pos : 1 ≤ δ) (hδ : ∀ v : V, δ ≤ (openNbr (createdGraph s) v).card) :
    (∑ u : V, ((s u).card : ℝ)) ≤
      (Fintype.card V : ℝ) ^ 2 * (1 + Real.log (δ : ℝ)) / (δ : ℝ) + (Fintype.card V : ℝ) := by
  classical
  let G := createdGraph s
  let n : ℕ := Fintype.card V
  have hδ_r_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hδ_ge1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ_pos
  have hlog_nn : 0 ≤ Real.log (δ : ℝ) := Real.log_nonneg hδ_ge1
  have hver : ∀ u : V, ((s u).card : ℝ) ≤ (n : ℝ) * (1 + Real.log (δ : ℝ)) / (δ : ℝ) + 1 := by
    intro u
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := Fintype.card_pos_iff.mpr ⟨u⟩
      exact_mod_cast this
    let U : Finset V := Finset.univ.erase u
    let cov : V → Finset V := fun x => (closedNbr G x).erase u
    let k : ℕ := Nat.floor ((n : ℝ) * Real.log (δ : ℝ) / (δ : ℝ)) + 1
    rcases exists_greedy_partial_domset G u δ hδ k with ⟨D, hDU, hDcard, hRbound⟩
    let R : Finset V := U \ D.biUnion cov
    let S' : Finset V := D ∪ R
    have hS'U : S' ⊆ U := Finset.union_subset hDU Finset.sdiff_subset
    have huS' : u ∉ S' := fun h => (Finset.mem_erase.mp (hS'U h)).1 rfl
    -- S' dominates all of V in G' = createdGraph (update s u S')
    have hcov_all : twoNeighborhood (createdGraph (Function.update s u S')) u = Finset.univ := by
      ext v
      simp only [mem_twoNeighborhood, Finset.mem_univ, iff_true]
      by_cases hvu : v = u
      · exact Or.inl hvu
      · have hvU : v ∈ U := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
        by_cases hvD : v ∈ D.biUnion cov
        · rcases Finset.mem_biUnion.mp hvD with ⟨x, hxD, hvx⟩
          have hxS' : x ∈ S' := Finset.mem_union_left R hxD
          have hxu : x ≠ u := (Finset.mem_erase.mp (hDU hxD)).1
          have hG'ux : (createdGraph (Function.update s u S')).Adj u x :=
            ⟨hxu.symm, Or.inl (by simp [hxS'])⟩
          rw [Finset.mem_erase, mem_closedNbr] at hvx
          rcases hvx.2 with rfl | hGxv
          · exact Or.inr (Or.inl hG'ux)
          · have hG'xv : (createdGraph (Function.update s u S')).Adj x v :=
              (createdGraph_update_adj_of_ne s u S' hxu hvu).mpr hGxv
            exact Or.inr (Or.inr ⟨x, hG'ux, hG'xv⟩)
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvU, hvD⟩
          have hvS' : v ∈ S' := Finset.mem_union_right D hvR
          exact Or.inr (Or.inl ⟨Ne.symm hvu, Or.inl (by simp [hvS'])⟩)
    -- Apply Nash equilibrium at u with deviation S'
    have hcost := hNE.2 u S' huS'
    unfold agentCost at hcost
    rw [hDiam u] at hcost
    simp only [Function.update_self] at hcost
    change α * ((s u).card : ℝ) + ((Finset.univ \ Finset.univ).card : ℝ) ≤
      α * (S'.card : ℝ) + ((Finset.univ \ twoNeighborhood (createdGraph (Function.update s u S')) u).card : ℝ) at hcost
    rw [hcov_all] at hcost
    simp only [Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, add_zero] at hcost
    have hsu_le_S' : ((s u).card : ℝ) ≤ (S'.card : ℝ) := by nlinarith
    have hS'_le : (S'.card : ℝ) ≤ (k : ℝ) + (R.card : ℝ) := by
      have h1 : S'.card ≤ D.card + R.card := Finset.card_union_le D R
      have h2 : S'.card ≤ k + R.card := le_trans h1 (Nat.add_le_add_right hDcard _)
      exact_mod_cast h2
    -- Bound k and |R|
    have hk_le : (k : ℝ) ≤ (n : ℝ) * Real.log (δ : ℝ) / (δ : ℝ) + 1 := by
      have hf : (Nat.floor ((n : ℝ) * Real.log (δ : ℝ) / (δ : ℝ)) : ℝ) ≤
          (n : ℝ) * Real.log (δ : ℝ) / (δ : ℝ) :=
        Nat.floor_le (by positivity)
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
    have hk_ge : (n : ℝ) * Real.log (δ : ℝ) / (δ : ℝ) ≤ (k : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * Real.log (δ : ℝ) / (δ : ℝ))
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
    have hR_le : (R.card : ℝ) ≤ (n : ℝ) / (δ : ℝ) := by
      have hexp_arg : -(k : ℝ) * (δ : ℝ) / (n : ℝ) ≤ -Real.log (δ : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have hmul : (n : ℝ) * Real.log (δ : ℝ) ≤ (k : ℝ) * (δ : ℝ) := by
          rwa [div_le_iff₀ hδ_r_pos] at hk_ge
        linarith
      calc (R.card : ℝ)
          ≤ (n : ℝ) * Real.exp (-(k : ℝ) * (δ : ℝ) / (n : ℝ)) := hRbound
        _ ≤ (n : ℝ) * Real.exp (-Real.log (δ : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hn_pos.le
        _ = (n : ℝ) / (δ : ℝ) := by
              rw [Real.exp_neg, Real.exp_log hδ_r_pos, div_eq_mul_inv]
    calc ((s u).card : ℝ)
        ≤ (S'.card : ℝ) := hsu_le_S'
      _ ≤ (k : ℝ) + (R.card : ℝ) := hS'_le
      _ ≤ ((n : ℝ) * Real.log (δ : ℝ) / (δ : ℝ) + 1) + (n : ℝ) / (δ : ℝ) := add_le_add hk_le hR_le
      _ = (n : ℝ) * (1 + Real.log (δ : ℝ)) / (δ : ℝ) + 1 := by ring
  calc (∑ u : V, ((s u).card : ℝ))
      ≤ ∑ _u : V, ((n : ℝ) * (1 + Real.log (δ : ℝ)) / (δ : ℝ) + 1) :=
          Finset.sum_le_sum fun u _ => hver u
    _ = (n : ℝ) * ((n : ℝ) * (1 + Real.log (δ : ℝ)) / (δ : ℝ) + 1) := by
          simp [n]; ring
    _ = (n : ℝ) ^ 2 * (1 + Real.log (δ : ℝ)) / (δ : ℝ) + (n : ℝ) := by ring

/-- **Theorem 7 (Matching $O(\sqrt{n \log n})$ Upper Bound for Diameter-2 Pure NEs).** -/
theorem diam2_poa_upper_bound_proof {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 < α)
    {s : StrategyProfile V} (hNE : IsPureNE α s) (hDiam : HasDiamLeTwo (createdGraph s)) :
    (∑ u : V, ((s u).card : ℝ)) ≤
      3 * (Fintype.card V : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) * (1 + Real.log (Fintype.card V : ℝ))) ∧
    socialCost α s ≤
      6 * Real.sqrt ((Fintype.card V : ℝ) * (1 + Real.log (Fintype.card V : ℝ))) *
        (α * ((Fintype.card V : ℝ) - 1)) := by
  classical
  let G := createdGraph s
  let n : ℕ := Fintype.card V
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  rcases Finset.exists_min_image (Finset.univ : Finset V) (fun v => (openNbr G v).card) hne with
    ⟨w, _, hw_min⟩
  let δ : ℕ := (openNbr G w).card
  -- Since n ≥ 2 and G has diameter ≤ 2, every vertex has degree ≥ 1, so δ ≥ 1
  have hδ_pos : 1 ≤ δ := by
    have hother : ∃ v : V, v ≠ w := by
      have hcard : 1 < Fintype.card V := by omega
      rcases Fintype.exists_ne_of_one_lt_card hcard w with ⟨v, hv⟩
      exact ⟨v, hv⟩
    rcases hother with ⟨v, hvw⟩
    have hvN2 : v ∈ twoNeighborhood G w := by rw [hDiam w]; exact Finset.mem_univ v
    rw [mem_twoNeighborhood] at hvN2
    rcases hvN2 with rfl | hwv | ⟨z, hwz, _⟩
    · exact absurd rfl hvw
    · exact Finset.card_pos.mpr ⟨v, mem_openNbr.mpr hwv⟩
    · exact Finset.card_pos.mpr ⟨z, mem_openNbr.mpr hwz⟩
  have hδ_le_n : δ ≤ n := Finset.card_le_univ _
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ_r_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hδ_r_ge1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ_pos
  have hδ_r_le_n : (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hδ_le_n
  have hlog_le : Real.log (δ : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hδ_r_pos hδ_r_le_n
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  let R : ℝ := Real.sqrt ((n : ℝ) * (1 + Real.log (n : ℝ)))
  have hR_ge1 : 1 ≤ R := by
    have hge : (1 : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ R := Real.sqrt_le_sqrt hge
  have hR_pos : 0 < R := by linarith
  have hR_sq : R * R = (n : ℝ) * (1 + Real.log (n : ℝ)) := Real.mul_self_sqrt (by nlinarith)
  have hedge : (∑ u : V, ((s u).card : ℝ)) ≤ 3 * (n : ℝ) * R := by
    by_cases hcase : (δ : ℝ) + 1 ≤ R
    · have h1 := diam2_sum_outdeg_le_two_mul_deg hα hNE hDiam w
      change (∑ u : V, ((s u).card : ℝ)) ≤ 2 * (n : ℝ) * ((δ : ℝ) + 1) at h1
      nlinarith
    · push Not at hcase
      have h2 := diam2_sum_outdeg_le_greedy hα hNE hDiam δ hδ_pos (fun v => hw_min v (Finset.mem_univ v))
      have hδ_big : R / 2 ≤ (δ : ℝ) := by linarith
      have hquot : (n : ℝ) ^ 2 * (1 + Real.log (δ : ℝ)) / (δ : ℝ) ≤ 2 * (n : ℝ) * R := by
        rw [div_le_iff₀ hδ_r_pos]
        have h1 : (n : ℝ) ^ 2 * (1 + Real.log (δ : ℝ)) ≤ (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) := by
          nlinarith
        have h2' : (n : ℝ) ^ 2 * (1 + Real.log (n : ℝ)) = (n : ℝ) * (R * R) := by
          rw [hR_sq]; ring
        have h3 : (n : ℝ) * (R * R) ≤ 2 * (n : ℝ) * R * (δ : ℝ) := by
          have hle : R ≤ 2 * (δ : ℝ) := by linarith
          have hnn : 0 ≤ (n : ℝ) * R := by positivity
          nlinarith
        linarith
      change (∑ u : V, ((s u).card : ℝ)) ≤ (n : ℝ) ^ 2 * (1 + Real.log (δ : ℝ)) / (δ : ℝ) + (n : ℝ) at h2
      nlinarith
  refine ⟨hedge, ?_⟩
  rw [socialCost_eq_of_hasDiamLeTwo α s hDiam]
  have hn_half : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
  have h1 : α * (∑ u : V, ((s u).card : ℝ)) ≤ α * (3 * (n : ℝ) * R) :=
    mul_le_mul_of_nonneg_left hedge hα.le
  have h2 : α * (3 * (n : ℝ) * R) ≤ 6 * R * (α * ((n : ℝ) - 1)) := by
    have : 0 ≤ α * R := mul_nonneg hα.le hR_pos.le
    nlinarith
  exact le_trans h1 h2

end TwoNMG
