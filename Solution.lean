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
import TwoNMG.PolarityGraph
import TwoNMG.Diam2UpperBound
import TwoNMG.TreeThreshold

/-!
# Complete Machine-Checked Proofs for the 2-Neighborhood Maximization Game

Exports all nine theorems from `Challenge.lean` with complete, sorry-free proofs
relying solely on standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace TwoNMG

theorem star_social_optimum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (α : ℝ) (hα0 : 0 < α) (hαn : α ≤ (Fintype.card V : ℝ)) :
    (∀ s : StrategyProfile V, IsValidProfile s →
      α * ((Fintype.card V : ℝ) - 1) ≤ socialCost α s) ∧
    (∃ s : StrategyProfile V, IsValidProfile s ∧ IsStarGraph (createdGraph s) ∧
      socialCost α s = α * ((Fintype.card V : ℝ) - 1)) :=
  star_social_optimum_proof α hα0 hαn

theorem connected_or_empty_of_isPureNE {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : ℝ} (hα : 0 < α) {s : StrategyProfile V} (hNE : IsPureNE α s) :
    (createdGraph s).Connected ∨ IsEmptyGraph (createdGraph s) :=
  connected_or_empty_of_isPureNE_proof hα hNE

theorem zero_indegree_dist_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα : 0 < α) {s : StrategyProfile V}
    (hNE : IsPureNE α s) (hConn : (createdGraph s).Connected)
    {u v : V} (hu : hasNoIncoming s u) (hv : hasNoIncoming s v) :
    v ∈ twoNeighborhood (createdGraph s) u :=
  zero_indegree_dist_le_two_proof hα hNE hConn hu hv

theorem polarity_graph_poa_lower_bound
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : 5 ≤ Fintype.card K)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ (Fintype.card K : ℝ) - 1) :
    let q := Fintype.card K
    ∃ s : StrategyProfile (Fin (q ^ 2 + q + 1)),
      IsPureNE α s ∧
      (createdGraph s).Connected ∧
      HasDiamLeTwo (createdGraph s) ∧
      (∀ u, 2 * (s u).card ≤ q + 2) ∧
      (((q : ℝ) + 1) / 2) * (α * ((q ^ 2 + q : ℕ) : ℝ)) ≤ socialCost α s :=
  polarity_graph_poa_lower_bound_proof K hq hα0 hα

theorem polarity_graph_strict_ne
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : 7 ≤ Fintype.card K)
    {α : ℝ} (hα0 : 0 < α) (hα : α < (Fintype.card K : ℝ) - 1) :
    let q := Fintype.card K
    ∃ s : StrategyProfile (Fin (q ^ 2 + q + 1)),
      IsStrictPureNE α s ∧
      (createdGraph s).Connected ∧
      HasDiamLeTwo (createdGraph s) ∧
      (((q : ℝ) + 1) / 2) * (α * ((q ^ 2 + q : ℕ) : ℝ)) ≤ socialCost α s :=
  polarity_graph_strict_ne_proof K hq hα0 hα

theorem exists_large_poa_ne_for_all_alpha
    {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ (n : ℕ) (s : StrategyProfile (Fin n)),
      2 ≤ n ∧
      IsStrictPureNE α s ∧
      (createdGraph s).Connected ∧
      HasDiamLeTwo (createdGraph s) ∧
      M ≤ Real.sqrt ((n : ℝ) - 1) / 2 ∧
      (Real.sqrt ((n : ℝ) - 1) / 2) * (α * ((n : ℝ) - 1)) ≤ socialCost α s :=
  exists_large_poa_ne_for_all_alpha_proof hα M

theorem diam2_poa_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 < α)
    {s : StrategyProfile V} (hNE : IsPureNE α s) (hDiam : HasDiamLeTwo (createdGraph s)) :
    (∑ u : V, ((s u).card : ℝ)) ≤
      3 * (Fintype.card V : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) * (1 + Real.log (Fintype.card V : ℝ))) ∧
    socialCost α s ≤
      6 * Real.sqrt ((Fintype.card V : ℝ) * (1 + Real.log (Fintype.card V : ℝ))) *
        (α * ((Fintype.card V : ℝ) - 1)) :=
  diam2_poa_upper_bound_proof hn hα hNE hDiam

theorem tree_conjecture_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {α : ℝ} (hα : ((Fintype.card V : ℝ) - 1) / 2 < α)
    {s : StrategyProfile V} (hNE : IsPureNE α s) :
    IsStarGraph (createdGraph s) ∨ IsEmptyGraph (createdGraph s) :=
  tree_conjecture_upper_bound_proof hn hα hNE

theorem tree_conjecture_lower_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ s : StrategyProfile (Fin (3 * r + 3)),
      IsPureNE (r : ℝ) s ∧
      (createdGraph s).Connected ∧
      ¬ IsStarGraph (createdGraph s) ∧
      ¬ IsEmptyGraph (createdGraph s) :=
  tree_conjecture_lower_bound_proof r hr

end TwoNMG
