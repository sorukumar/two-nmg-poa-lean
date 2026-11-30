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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Foundational Theorems for the 2-Neighborhood Maximization Game

Proves Theorems 1–3 from `Challenge.lean`:
1. `star_social_optimum` — exact social optimum $\alpha(n - 1)$ for all $0 < \alpha \le n$.
2. `connected_or_empty_of_isPureNE` — every Pure NE induces a connected or empty graph.
3. `zero_indegree_dist_le_two` — no two in-degree-0 agents have distance $> 2$ in a connected NE.
-/

@[expose] public section

namespace TwoNMG

/-! ### Component counting and social optimum (Theorem 1) -/

/-- Removing a single purchased edge increases the number of connected components by at most 1. -/
private lemma card_components_erase_le {V : Type*} [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) (u v : V)
    [Fintype (createdGraph s).ConnectedComponent]
    [Fintype (createdGraph (Function.update s u ((s u).erase v))).ConnectedComponent] :
    Fintype.card (createdGraph (Function.update s u ((s u).erase v))).ConnectedComponent ≤
      Fintype.card (createdGraph s).ConnectedComponent + 1 := by
  classical
  let G := createdGraph s
  let G' := createdGraph (Function.update s u ((s u).erase v))
  have hsub : ∀ a b : V, G'.Adj a b → G.Adj a b := by
    intro a b ⟨hne, hab⟩
    refine ⟨hne, ?_⟩
    rcases hab with h1 | h2
    · left
      by_cases hau : a = u
      · subst a; rw [Function.update_self] at h1; exact Finset.mem_of_mem_erase h1
      · rwa [Function.update_of_ne hau] at h1
    · right
      by_cases hbu : b = u
      · subst b; rw [Function.update_self] at h2; exact Finset.mem_of_mem_erase h2
      · rwa [Function.update_of_ne hbu] at h2
  have hwalk : ∀ {a b : V}, G.Walk a b →
      G'.Reachable a b ∨ ((G'.Reachable a u ∨ G'.Reachable a v) ∧
                          (G'.Reachable b u ∨ G'.Reachable b v)) := by
    intro a b p
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons x y z hxy p ih =>
      have hstep : G'.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        by_cases hG' : G'.Adj x y
        · exact Or.inl hG'
        · right
          rcases hxy with ⟨hne, hx | hy⟩
          · by_cases hxu : x = u
            · subst x
              by_cases hyv : y = v
              · exact Or.inl ⟨rfl, hyv⟩
              · exfalso; apply hG'
                refine ⟨hne, Or.inl ?_⟩
                rw [Function.update_self]
                exact Finset.mem_erase.mpr ⟨hyv, hx⟩
            · exfalso; apply hG'
              refine ⟨hne, Or.inl ?_⟩
              rwa [Function.update_of_ne hxu]
          · by_cases hyu : y = u
            · subst y
              by_cases hxv : x = v
              · exact Or.inr ⟨hxv, rfl⟩
              · exfalso; apply hG'
                refine ⟨hne, Or.inr ?_⟩
                rw [Function.update_self]
                exact Finset.mem_erase.mpr ⟨hxv, hy⟩
            · exfalso; apply hG'
              refine ⟨hne, Or.inr ?_⟩
              rwa [Function.update_of_ne hyu]
      rcases hstep with hG'xy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hreach | ⟨hmid, hdst⟩
        · exact Or.inl (hG'xy.reachable.trans hreach)
        · right
          refine ⟨?_, hdst⟩
          rcases hmid with hu | hv
          · exact Or.inl (hG'xy.reachable.trans hu)
          · exact Or.inr (hG'xy.reachable.trans hv)
      · right
        refine ⟨Or.inl (SimpleGraph.Reachable.refl _), ?_⟩
        rcases ih with hreach | ⟨_, hdst⟩
        · exact Or.inr hreach.symm
        · exact hdst
      · right
        refine ⟨Or.inr (SimpleGraph.Reachable.refl _), ?_⟩
        rcases ih with hreach | ⟨_, hdst⟩
        · exact Or.inl hreach.symm
        · exact hdst
  let φ : G'.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (fun a => G.connectedComponentMk a) (fun a b hab =>
      SimpleGraph.ConnectedComponent.eq.mpr
        (hab.map ({ toFun := id, map_rel' := fun {x y} h => hsub x y h } : G' →g G)))
  let cv : G'.ConnectedComponent := G'.connectedComponentMk v
  have hinj : Set.InjOn φ ((Finset.univ.erase cv : Finset G'.ConnectedComponent) : Set _) := by
    intro c1 hc1 c2 hc2 hφ
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hc1 hc2
    rcases c1.exists_rep with ⟨a, rfl⟩
    rcases c2.exists_rep with ⟨b, rfl⟩
    have hreachG : G.Reachable a b := SimpleGraph.ConnectedComponent.eq.mp hφ
    rcases hreachG with ⟨p⟩
    rcases hwalk p with hreachG' | ⟨ha | ha, hb | hb⟩
    · exact SimpleGraph.ConnectedComponent.eq.mpr hreachG'
    · exact SimpleGraph.ConnectedComponent.eq.mpr (ha.trans hb.symm)
    · exfalso; exact hc2 (SimpleGraph.ConnectedComponent.eq.mpr hb)
    · exfalso; exact hc1 (SimpleGraph.ConnectedComponent.eq.mpr ha)
    · exfalso; exact hc1 (SimpleGraph.ConnectedComponent.eq.mpr ha)
  have hcard1 : (Finset.univ.erase cv).card ≤ Fintype.card G.ConnectedComponent := by
    calc (Finset.univ.erase cv).card
        = ((Finset.univ.erase cv).image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset G.ConnectedComponent).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card G.ConnectedComponent := Finset.card_univ
  have hcard2 : (Finset.univ.erase cv).card + 1 = Fintype.card G'.ConnectedComponent := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ cv), Finset.card_univ]
    have hpos : 0 < Fintype.card G'.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨cv⟩
    omega
  change Fintype.card G'.ConnectedComponent ≤ Fintype.card G.ConnectedComponent + 1
  omega

/-- Fundamental component-edge inequality: `|components(G(s))| + ∑ |s u| ≥ |V|`. -/
lemma card_components_add_sum_outdeg_ge {V : Type*} [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) [Fintype (createdGraph s).ConnectedComponent] :
    Fintype.card V ≤ Fintype.card (createdGraph s).ConnectedComponent + ∑ u : V, (s u).card := by
  classical
  suffices h : ∀ m : ℕ, ∀ (s : StrategyProfile V) [Fintype (createdGraph s).ConnectedComponent],
      ∑ u : V, (s u).card = m →
      Fintype.card V ≤ Fintype.card (createdGraph s).ConnectedComponent + m by
    exact h (∑ u : V, (s u).card) s rfl
  intro m
  induction m with
  | zero =>
    intro s _ hsum
    have hempty : ∀ u : V, s u = ∅ := by
      intro u
      have h0 : (s u).card = 0 := by
        have hle := Finset.single_le_sum (f := fun x => (s x).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        omega
      exact Finset.card_eq_zero.mp h0
    have hnoedge : ∀ a b : V, ¬ (createdGraph s).Adj a b := by
      rintro a b ⟨_, h | h⟩ <;> simp [hempty] at h
    have hinj : Function.Injective (createdGraph s).connectedComponentMk := by
      intro a b hab
      rcases SimpleGraph.ConnectedComponent.eq.mp hab with ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hnoedge _ _)
    have hle := Fintype.card_le_of_injective _ hinj
    omega
  | succ m ih =>
    intro s _ hsum
    have hne : ∃ u : V, (s u).Nonempty := by
      by_contra hall
      push Not at hall
      have h0 : ∑ u : V, (s u).card = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.card_eq_zero.mpr (hall u)
      omega
    rcases hne with ⟨u, v, hv⟩
    let s' := Function.update s u ((s u).erase v)
    have hsum' : ∑ x : V, (s' x).card = m := by
      have h1 : ∑ x : V, (s' x).card + 1 = ∑ x : V, (s x).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ (fun x => (s x).card) (Finset.mem_univ u)]
        have hrest : ∑ x ∈ Finset.univ.erase u, (s' x).card =
            ∑ x ∈ Finset.univ.erase u, (s x).card := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
          simp [s', hxu]
        rw [hrest]
        have hu : (s' u).card + 1 = (s u).card := by
          simp only [s', Function.update_self]
          exact Finset.card_erase_add_one hv
        omega
      omega
    let _ : Fintype (createdGraph s').ConnectedComponent := Fintype.ofFinite _
    have hih := ih s' hsum'
    have hcomp : Fintype.card (createdGraph s').ConnectedComponent ≤ Fintype.card (createdGraph s).ConnectedComponent + 1 := card_components_erase_le s u v
    omega

/-- **Theorem 1 (Social Optimum).** For all $0 < \alpha \le n$, the star graph achieves the
minimum social cost $\alpha(n - 1)$ among all valid strategy profiles. -/
theorem star_social_optimum_proof {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (α : ℝ) (hα0 : 0 < α) (hαn : α ≤ (Fintype.card V : ℝ)) :
    (∀ s : StrategyProfile V, IsValidProfile s →
      α * ((Fintype.card V : ℝ) - 1) ≤ socialCost α s) ∧
    (∃ s : StrategyProfile V, IsValidProfile s ∧ IsStarGraph (createdGraph s) ∧
      socialCost α s = α * ((Fintype.card V : ℝ) - 1)) := by
  classical
  constructor
  · intro s _hValid
    let G := createdGraph s
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let n : ℕ := Fintype.card V
    let k : ℕ := Fintype.card G.ConnectedComponent
    let m : ℕ := ∑ u : V, (s u).card
    have hkm : n ≤ k + m := card_components_add_sum_outdeg_ge s
    let compSet : G.ConnectedComponent → Finset V :=
      fun c => Finset.univ.filter (fun v => G.connectedComponentMk v = c)
    have hcomp_pos : ∀ c : G.ConnectedComponent, 1 ≤ (compSet c).card := by
      intro c
      rcases c.exists_rep with ⟨v, hv⟩
      exact Finset.card_pos.mpr ⟨v, by simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv⟩
    have hsum_comp : ∑ c : G.ConnectedComponent, (compSet c).card = n := by
      have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
        (t := (Finset.univ : Finset G.ConnectedComponent))
        (f := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
      simpa [compSet, n] using hpart.symm
    have hkn : k ≤ n := by
      have h1 : k = ∑ _c : G.ConnectedComponent, 1 := by simp [k]
      rw [h1, ← hsum_comp]
      exact Finset.sum_le_sum fun c _ => hcomp_pos c
    have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
    have hmiss_vert : ∀ u : V, n - (compSet (G.connectedComponentMk u)).card ≤
        (Finset.univ \ twoNeighborhood G u).card := by
      intro u
      have hsub : twoNeighborhood G u ⊆ compSet (G.connectedComponentMk u) := by
        intro v hv
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact SimpleGraph.ConnectedComponent.eq.mpr (reachable_of_mem_twoNeighborhood hv).symm
      have hcard := Finset.card_le_card hsub
      have htot := card_sdiff_univ (twoNeighborhood G u)
      omega
    have hsum_miss_nat : ∑ c : G.ConnectedComponent, (compSet c).card * (n - (compSet c).card) ≤
        ∑ u : V, (Finset.univ \ twoNeighborhood G u).card := by
      calc ∑ c : G.ConnectedComponent, (compSet c).card * (n - (compSet c).card)
          = ∑ c : G.ConnectedComponent, ∑ _u ∈ compSet c, (n - (compSet c).card) := by
              refine Finset.sum_congr rfl fun c _ => by simp
        _ = ∑ c : G.ConnectedComponent, ∑ u ∈ compSet c, (n - (compSet (G.connectedComponentMk u)).card) := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u hu => ?_
              simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rw [hu]
        _ = ∑ u : V, (n - (compSet (G.connectedComponentMk u)).card) := by
              exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := G.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
                (fun u => n - (compSet (G.connectedComponentMk u)).card)
        _ ≤ ∑ u : V, (Finset.univ \ twoNeighborhood G u).card :=
              Finset.sum_le_sum fun u _ => hmiss_vert u
    have halg : (k - 1) * n ≤ ∑ c : G.ConnectedComponent, (compSet c).card * (n - (compSet c).card) := by
      zify [hk_pos, hkn]
      have hle_n : ∀ c : G.ConnectedComponent, (compSet c).card ≤ n := fun c =>
        Finset.card_le_univ (compSet c)
      have hsum_z : ∑ c : G.ConnectedComponent, ((compSet c).card : ℤ) = (n : ℤ) := by
        exact_mod_cast hsum_comp
      have hsum_sub : ∑ c : G.ConnectedComponent, (((compSet c).card : ℤ) - 1) = (n : ℤ) - (k : ℤ) := by
        rw [Finset.sum_sub_distrib, hsum_z]
        simp [k]
      have hsq : ∑ c : G.ConnectedComponent, (((compSet c).card : ℤ) - 1) ^ 2 ≤
          ((n : ℤ) - (k : ℤ)) ^ 2 := by
        rw [← hsum_sub]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun c _ => by
          have := hcomp_pos c; omega
      have hsq_exp : ∑ c : G.ConnectedComponent, (((compSet c).card : ℤ) - 1) ^ 2 =
          (∑ c : G.ConnectedComponent, ((compSet c).card : ℤ) ^ 2) - 2 * (n : ℤ) + (k : ℤ) := by
        have h1 : ∀ c : G.ConnectedComponent,
            (((compSet c).card : ℤ) - 1) ^ 2 = ((compSet c).card : ℤ) ^ 2 - 2 * ((compSet c).card : ℤ) + 1 :=
          fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_z]
        simp [k]
      have hrewrite : ∑ c : G.ConnectedComponent, ((compSet c).card : ℤ) * ((n - (compSet c).card : ℕ) : ℤ) =
          (n : ℤ) ^ 2 - ∑ c : G.ConnectedComponent, ((compSet c).card : ℤ) ^ 2 := by
        have hterm : ∀ c : G.ConnectedComponent,
            ((compSet c).card : ℤ) * ((n - (compSet c).card : ℕ) : ℤ) =
            (n : ℤ) * ((compSet c).card : ℤ) - ((compSet c).card : ℤ) ^ 2 := by
          intro c
          rw [Nat.cast_sub (hle_n c)]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_z]
        ring
      rw [hrewrite]
      have hkn_z : (k : ℤ) ≤ (n : ℤ) := by exact_mod_cast hkn
      have hk1_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
      nlinarith
    have hmiss_real : (((k - 1) * n : ℕ) : ℝ) ≤
        ∑ u : V, ((Finset.univ \ twoNeighborhood G u).card : ℝ) := by
      exact_mod_cast le_trans halg hsum_miss_nat
    have hsocial : socialCost α s =
        α * (m : ℝ) + ∑ u : V, ((Finset.univ \ twoNeighborhood G u).card : ℝ) := by
      unfold socialCost agentCost
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [m, G]
    rw [hsocial]
    have hkm_r : (n : ℝ) ≤ (k : ℝ) + (m : ℝ) := by exact_mod_cast hkm
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hkm1_r : (((k - 1) * n : ℕ) : ℝ) = ((k : ℝ) - 1) * (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hkm1_r] at hmiss_real
    have h1 : α * ((n : ℝ) - (k : ℝ)) ≤ α * (m : ℝ) := by nlinarith
    have h2 : ((k : ℝ) - 1) * α ≤ ((k : ℝ) - 1) * (n : ℝ) := by nlinarith
    linarith
  · let c : V := Classical.arbitrary V
    let s : StrategyProfile V := fun u => if u = c then ∅ else {c}
    refine ⟨s, ?_, ?_, ?_⟩
    · intro u
      by_cases huc : u = c
      · subst u; simp [s]
      · simp [s, huc]
    · refine ⟨c, fun u v => ?_⟩
      simp only [createdGraph, s]
      constructor
      · rintro ⟨hne, h | h⟩
        · by_cases huc : u = c
          · simp [huc] at h
          · simp [huc] at h; exact Or.inr ⟨h, huc⟩
        · by_cases hvc : v = c
          · simp [hvc] at h
          · simp [hvc] at h; exact Or.inl ⟨h, hvc⟩
      · rintro (⟨rfl, hvc⟩ | ⟨rfl, huc⟩)
        · exact ⟨hvc.symm, Or.inr (by simp [hvc])⟩
        · exact ⟨huc, Or.inl (by simp [huc])⟩
    · have hDiam : HasDiamLeTwo (createdGraph s) := by
        intro u
        ext v
        simp only [mem_twoNeighborhood, Finset.mem_univ, iff_true]
        by_cases hvu : v = u
        · exact Or.inl hvu
        · by_cases huc : u = c
          · subst u
            refine Or.inr (Or.inl ⟨Ne.symm hvu, Or.inr ?_⟩)
            simp [s, hvu]
          · by_cases hvc : v = c
            · subst v
              refine Or.inr (Or.inl ⟨huc, Or.inl ?_⟩)
              simp [s, huc]
            · refine Or.inr (Or.inr ⟨c, ⟨huc, Or.inl (by simp [s, huc])⟩,
                ⟨Ne.symm hvc, Or.inr (by simp [s, hvc])⟩⟩)
      rw [socialCost_eq_of_hasDiamLeTwo α s hDiam]
      have hsum : (∑ u : V, ((s u).card : ℝ)) = (Fintype.card V : ℝ) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
        have hc0 : ((s c).card : ℝ) = 0 := by simp [s]
        have hrest : ∑ u ∈ Finset.univ.erase c, ((s u).card : ℝ) =
            ∑ _u ∈ Finset.univ.erase c, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have huc : u ≠ c := (Finset.mem_erase.mp hu).1
          simp [s, huc]
        rw [hc0, zero_add, hrest, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hsum]

/-! ### Connected-or-Empty Dichotomy (Theorem 2) -/

/-- Dropping a single bought edge `b ∈ s a` loses at most `|closedNbr G b| - 1` vertices
from `a`'s 2-neighborhood, so in any Pure NE, `α + 1 ≤ |closedNbr G b|`. -/
lemma alpha_add_one_le_closedNbr_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} {s : StrategyProfile V} (hNE : IsPureNE α s)
    {a b : V} (hb : b ∈ s a) :
    α + 1 ≤ ((closedNbr (createdGraph s) b).card : ℝ) := by
  classical
  let G := createdGraph s
  let S' := (s a).erase b
  let s' := Function.update s a S'
  let G' := createdGraph s'
  have haS' : a ∉ S' := fun h => hNE.1 a (Finset.mem_of_mem_erase h)
  have hcost := hNE.2 a S' haS'
  have hsub : twoNeighborhood G a \ twoNeighborhood G' a ⊆ (closedNbr G b).erase a := by
    intro z hz
    rw [Finset.mem_sdiff, mem_twoNeighborhood, mem_twoNeighborhood] at hz
    rcases hz with ⟨hzG, hzG'⟩
    have hza : z ≠ a := fun h => hzG' (Or.inl h)
    rw [Finset.mem_erase, mem_closedNbr]
    refine ⟨hza, ?_⟩
    have hadj_other : ∀ x y : V, G.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ G'.Adj x y := by
      rintro x y ⟨hne, h | h⟩
      · by_cases hxa : x = a
        · subst x
          by_cases hyb : y = b
          · exact Or.inl ⟨rfl, hyb⟩
          · exact Or.inr (Or.inr ⟨hne, Or.inl (by simp [s', S', hyb, h])⟩)
        · exact Or.inr (Or.inr ⟨hne, Or.inl (by simp [s', hxa, h])⟩)
      · by_cases hya : y = a
        · subst y
          by_cases hxb : x = b
          · exact Or.inr (Or.inl ⟨hxb, rfl⟩)
          · exact Or.inr (Or.inr ⟨hne, Or.inr (by simp [s', S', hxb, h])⟩)
        · exact Or.inr (Or.inr ⟨hne, Or.inr (by simp [s', hya, h])⟩)
    rcases hzG with hza' | haz | ⟨t, hat, htz⟩
    · exact absurd hza' hza
    · rcases hadj_other a z haz with ⟨_, rfl⟩ | ⟨hab, hza'⟩ | h'
      · exact Or.inl rfl
      · exact absurd hza' hza
      · exact absurd (Or.inr (Or.inl h')) hzG'
    · rcases hadj_other a t hat with ⟨_, rfl⟩ | ⟨_, hta⟩ | hat'
      · exact Or.inr htz
      · exact absurd hta.symm hat.ne
      · rcases hadj_other t z htz with ⟨hta, _⟩ | ⟨_, hza'⟩ | htz'
        · exact absurd hta hat.ne.symm
        · exact absurd hza' hza
        · exact absurd (Or.inr (Or.inr ⟨t, hat', htz'⟩)) hzG'
  have hdiff : (Finset.univ \ twoNeighborhood G' a).card ≤
      (Finset.univ \ twoNeighborhood G a).card + (twoNeighborhood G a \ twoNeighborhood G' a).card := by
    have hsub2 : Finset.univ \ twoNeighborhood G' a ⊆
        (Finset.univ \ twoNeighborhood G a) ∪ (twoNeighborhood G a \ twoNeighborhood G' a) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
      by_cases h : x ∈ twoNeighborhood G a
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl h
    exact le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
  have hcard_er : ((closedNbr G b).erase a).card + 1 = (closedNbr G b).card := by
    apply Finset.card_erase_add_one
    rw [mem_closedNbr]
    exact Or.inr (createdGraph_adj_of_mem hNE.1 hb).symm
  have hcard_S' : (S'.card : ℝ) + 1 = ((s a).card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hb
  have hle_er : ((twoNeighborhood G a \ twoNeighborhood G' a).card : ℝ) ≤
      (((closedNbr G b).erase a).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdiff_r : ((Finset.univ \ twoNeighborhood G' a).card : ℝ) ≤
      ((Finset.univ \ twoNeighborhood G a).card : ℝ) +
      ((twoNeighborhood G a \ twoNeighborhood G' a).card : ℝ) := by
    exact_mod_cast hdiff
  have hcard_er_r : (((closedNbr G b).erase a).card : ℝ) + 1 = ((closedNbr G b).card : ℝ) := by
    exact_mod_cast hcard_er
  unfold agentCost at hcost
  simp only [Function.update_self] at hcost
  change α * ((s a).card : ℝ) + ((Finset.univ \ twoNeighborhood G a).card : ℝ) ≤
    α * (S'.card : ℝ) + ((Finset.univ \ twoNeighborhood G' a).card : ℝ) at hcost
  rw [← hcard_S'] at hcost
  change α + 1 ≤ ((closedNbr G b).card : ℝ)
  linarith

/-- **Theorem 2 (Connected-or-Empty Dichotomy).** Every Pure NE induces either a connected
graph or the empty graph. -/
theorem connected_or_empty_of_isPureNE_proof {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : ℝ} (_hα : 0 < α) {s : StrategyProfile V} (hNE : IsPureNE α s) :
    (createdGraph s).Connected ∨ IsEmptyGraph (createdGraph s) := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨hNotConn, hNotEmpty⟩
  unfold IsEmptyGraph at hNotEmpty
  push Not at hNotEmpty
  rcases hNotEmpty with ⟨x, y, hxy⟩
  have hab : ∃ a b : V, b ∈ s a := by
    rcases hxy with ⟨_, h1 | h2⟩
    · exact ⟨x, y, h1⟩
    · exact ⟨y, x, h2⟩
  rcases hab with ⟨a, b, hba⟩
  have hex_unreach : ∃ w : V, ¬ (createdGraph s).Reachable w b := by
    by_contra hall
    push Not at hall
    apply hNotConn
    exact SimpleGraph.Connected.mk fun u v => (hall u).trans (hall v).symm
  rcases hex_unreach with ⟨w, hw⟩
  have hcl : α + 1 ≤ ((closedNbr (createdGraph s) b).card : ℝ) :=
    alpha_add_one_le_closedNbr_of_mem hNE hba
  let G := createdGraph s
  let S' := insert b (s w)
  let s' := Function.update s w S'
  let G' := createdGraph s'
  have hwb : w ≠ b := by rintro rfl; exact hw (SimpleGraph.Reachable.refl _)
  have hbw_not : b ∉ s w := fun hmem =>
    hw (createdGraph_adj_of_mem hNE.1 hmem).reachable
  have hwS' : w ∉ S' := by
    simp [S', hwb, hNE.1 w]
  have hcost := hNE.2 w S' hwS'
  have hmono : ∀ p q : V, G.Adj p q → G'.Adj p q := by
    rintro p q ⟨hne, h1 | h2⟩
    · refine ⟨hne, Or.inl ?_⟩
      by_cases hpw : p = w
      · subst p; simp [s', S', h1]
      · simp [s', hpw, h1]
    · refine ⟨hne, Or.inr ?_⟩
      by_cases hqw : q = w
      · subst q; simp [s', S', h2]
      · simp [s', hqw, h2]
  have hN2_sub : twoNeighborhood G w ⊆ twoNeighborhood G' w := by
    intro z hz
    rw [mem_twoNeighborhood] at hz ⊢
    rcases hz with rfl | h1 | ⟨t, h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hmono _ _ h1))
    · exact Or.inr (Or.inr ⟨t, hmono _ _ h1, hmono _ _ h2⟩)
  have hcl_sub : closedNbr G b ⊆ twoNeighborhood G' w := by
    intro z hz
    rw [mem_closedNbr] at hz
    rw [mem_twoNeighborhood]
    have hG'wb : G'.Adj w b := ⟨hwb, Or.inl (by simp [s', S'])⟩
    rcases hz with rfl | hbz
    · exact Or.inr (Or.inl hG'wb)
    · exact Or.inr (Or.inr ⟨b, hG'wb, hmono b z hbz⟩)
  have hdisj : Disjoint (twoNeighborhood G w) (closedNbr G b) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [mem_closedNbr] at hz2
    have hreach_wz : G.Reachable w z := reachable_of_mem_twoNeighborhood hz1
    have hreach_zb : G.Reachable z b := by
      rcases hz2 with rfl | hbz
      · exact SimpleGraph.Reachable.refl _
      · exact hbz.symm.reachable
    exact hw (hreach_wz.trans hreach_zb)
  have hcard_N2 : (twoNeighborhood G w).card + (closedNbr G b).card ≤ (twoNeighborhood G' w).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hN2_sub hcl_sub)
  have hcard_miss : (Finset.univ \ twoNeighborhood G' w).card + (closedNbr G b).card ≤
      (Finset.univ \ twoNeighborhood G w).card := by
    have h1 := card_sdiff_univ (twoNeighborhood G w)
    have h2 := card_sdiff_univ (twoNeighborhood G' w)
    omega
  have hcard_S' : (S'.card : ℝ) = ((s w).card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_of_notMem hbw_not
  have hcard_miss_r : ((Finset.univ \ twoNeighborhood G' w).card : ℝ) + ((closedNbr G b).card : ℝ) ≤
      ((Finset.univ \ twoNeighborhood G w).card : ℝ) := by
    exact_mod_cast hcard_miss
  unfold agentCost at hcost
  simp only [Function.update_self] at hcost
  change α * ((s w).card : ℝ) + ((Finset.univ \ twoNeighborhood G w).card : ℝ) ≤
    α * (S'.card : ℝ) + ((Finset.univ \ twoNeighborhood G' w).card : ℝ) at hcost
  change α + 1 ≤ ((closedNbr G b).card : ℝ) at hcl
  rw [hcard_S'] at hcost
  linarith

/-! ### Zero-Indegree Diameter-2 Obstruction (Theorem 3) -/

/-- Helper for Theorem 3: if `u, v` both have in-degree 0, `v ∉ N_2(G, u)`, and
`agentCost α s v ≤ agentCost α s u`, then `u` strictly improves by copying `s v`. -/
private lemma zero_indegree_copy_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} {s : StrategyProfile V} (hNE : IsPureNE α s) (hConn : (createdGraph s).Connected)
    {u v : V} (hu : hasNoIncoming s u) (hv : hasNoIncoming s v)
    (hnot : v ∉ twoNeighborhood (createdGraph s) u)
    (hcost_le : agentCost α s v ≤ agentCost α s u) : False := by
  classical
  let G := createdGraph s
  let s' := Function.update s u (s v)
  let G' := createdGraph s'
  have huv : u ≠ v := by
    rintro rfl
    exact hnot (self_mem_twoNeighborhood G u)
  have hnot_symm : u ∉ twoNeighborhood G v := fun h => hnot (twoNeighborhood_symm h)
  have hv_nonempty : ∃ w₀ : V, w₀ ∈ s v := by
    rcases hConn v u with ⟨p⟩
    cases p with
    | nil => exact absurd rfl huv.symm
    | @cons _ w₀ _ hvw₀ _ =>
      rcases hvw₀ with ⟨_, h1 | h2⟩
      · exact ⟨w₀, h1⟩
      · exact absurd h2 (hv w₀)
  have hsub : insert u (twoNeighborhood G v) ⊆ twoNeighborhood G' u := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxu | hxv
    · subst x
      exact self_mem_twoNeighborhood G' u
    · rw [mem_twoNeighborhood] at hxv ⊢
      rcases hxv with hxv' | hvx | ⟨w, hvw, hwx⟩
      · subst x
        rcases hv_nonempty with ⟨w₀, hw₀⟩
        have hw₀v : w₀ ≠ v := fun h => hNE.1 v (h ▸ hw₀)
        have hw₀u : w₀ ≠ u := fun h => hu v (h ▸ hw₀)
        refine Or.inr (Or.inr ⟨w₀, ⟨hw₀u.symm, Or.inl (by simp [s', hw₀])⟩,
            ⟨hw₀v, Or.inr (by simp [s', huv.symm, hw₀])⟩⟩)
      · have hxs : x ∈ s v := by
          rcases hvx with ⟨_, h1 | h2⟩
          · exact h1
          · exact absurd h2 (hv x)
        have hxu : x ≠ u := fun h => hu v (h ▸ hxs)
        exact Or.inr (Or.inl ⟨hxu.symm, Or.inl (by simp [s', hxs])⟩)
      · have hws : w ∈ s v := by
          rcases hvw with ⟨_, h1 | h2⟩
          · exact h1
          · exact absurd h2 (hv w)
        have hwu : w ≠ u := fun h => hu v (h ▸ hws)
        have hxu : x ≠ u := by
          rintro rfl
          exact hnot_symm (mem_twoNeighborhood.mpr (Or.inr (Or.inr ⟨w, hvw, hwx⟩)))
        have hG'wx : G'.Adj w x := (createdGraph_update_adj_of_ne s u (s v) hwu hxu).mpr hwx
        exact Or.inr (Or.inr ⟨w, ⟨hwu.symm, Or.inl (by simp [s', hws])⟩, hG'wx⟩)
  have hcard : (twoNeighborhood G v).card + 1 ≤ (twoNeighborhood G' u).card := by
    rw [← Finset.card_insert_of_notMem hnot_symm]
    exact Finset.card_le_card hsub
  have hmiss : (Finset.univ \ twoNeighborhood G' u).card + 1 ≤
      (Finset.univ \ twoNeighborhood G v).card := by
    have h1 := card_sdiff_univ (twoNeighborhood G v)
    have h2 := card_sdiff_univ (twoNeighborhood G' u)
    omega
  have hcost_u := hNE.2 u (s v) (hu v)
  have hmiss_r : ((Finset.univ \ twoNeighborhood G' u).card : ℝ) + 1 ≤
      ((Finset.univ \ twoNeighborhood G v).card : ℝ) := by
    exact_mod_cast hmiss
  unfold agentCost at hcost_u hcost_le
  simp only [Function.update_self] at hcost_u
  change α * ((s u).card : ℝ) + ((Finset.univ \ twoNeighborhood G u).card : ℝ) ≤
    α * ((s v).card : ℝ) + ((Finset.univ \ twoNeighborhood G' u).card : ℝ) at hcost_u
  linarith

/-- **Theorem 3 (Zero-Indegree Diameter-2 Obstruction).** In any connected Pure NE, any two
agents with in-degree 0 lie within hop-distance 2 of each other. -/
theorem zero_indegree_dist_le_two_proof {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (_hα : 0 < α) {s : StrategyProfile V}
    (hNE : IsPureNE α s) (hConn : (createdGraph s).Connected)
    {u v : V} (hu : hasNoIncoming s u) (hv : hasNoIncoming s v) :
    v ∈ twoNeighborhood (createdGraph s) u := by
  by_contra hnot
  rcases le_total (agentCost α s v) (agentCost α s u) with hle | hle
  · exact zero_indegree_copy_contradiction hNE hConn hu hv hnot hle
  · exact zero_indegree_copy_contradiction hNE hConn hv hu
      (fun h => hnot (twoNeighborhood_symm h)) hle

end TwoNMG
