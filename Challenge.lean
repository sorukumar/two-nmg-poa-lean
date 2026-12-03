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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Real.Sqrt

/-!
# Sharp Price of Anarchy and Tree-Conjecture Thresholds for the 2-Neighborhood Maximization Game

States nine theorems on the 2-Neighborhood Maximization Game (2-NMG) introduced by
De La Haye, Lenzner, Schmand, and Schröder (CIAC 2025, arXiv:2502.06561):
1. `star_social_optimum` — exact social optimum $\alpha(n - 1)$ for all $0 < \alpha \le n$.
2. `connected_or_empty_of_isPureNE` — every Pure NE induces a connected or empty graph.
3. `zero_indegree_dist_le_two` — no two in-degree-0 agents have distance $> 2$ in a connected NE.
4. `polarity_graph_poa_lower_bound` — existential lower bound: for every finite field
   $|K| = q \ge 5$ and $0 < \alpha \le q - 1$, there exists a connected diameter-2 Pure NE
   on $n = q^2 + q + 1$ agents with outdegrees $\le \lfloor(q+2)/2\rfloor$ and social cost
   at least $((q+1)/2) \cdot \alpha(n-1)$ (constructed in the Solution via a balanced
   orientation of the Erdős–Rényi polarity graph $G_q$), exponentially improving CIAC 2025
   Theorems 3 and 17 from $\Omega(\log(n/\alpha))$ to $\Omega(\sqrt{n})$ along $n = q^2+q+1$.
5. `polarity_graph_strict_ne` & `exists_large_poa_ne_for_all_alpha` — existential strict
   Pure NE lower bounds (unique best response for every agent, zero tie-breaking): for every
   finite field $|K| = q \ge 7$ and $0 < \alpha < q - 1$, there exists a connected diameter-2
   strict Pure NE on $n = q^2 + q + 1$ agents with social cost at least $((q+1)/2) \cdot \alpha(n-1)$;
   moreover, for every fixed $\alpha > 0$ and every $M$, there exist $n \ge 2$ and a connected
   diameter-2 strict Pure NE with social cost factor at least $\sqrt{n-1}/2 \ge M$.
6. `diam2_poa_upper_bound` — matching $O(\sqrt{n \log n})$ edge and PoA upper bound for all
   diameter-2 Pure NEs on $n \ge 2$ agents.
7. `tree_conjecture_upper_bound` & `tree_conjecture_lower_bound` — bounds for the CIAC 2025
   Section 5 Tree Conjecture threshold: every Pure NE is a star or empty whenever
   $\alpha > (n - 1)/2$ (for all $n \ge 3$), while along the infinite subsequence
   $n = 3r + 3$ ($r \ge 3$, i.e. $n \equiv 0 \pmod 3$, $n \ge 12$) there exists a connected
   non-star Pure NE at $\alpha = r = (n - 3)/3$.
-/

@[expose] public section

namespace TwoNMG

/-- A strategy profile assigning each agent a finite set of other agents to connect to. -/
abbrev StrategyProfile (V : Type*) := V → Finset V

/-- A strategy profile is valid if no agent creates a self-loop. -/
def IsValidProfile {V : Type*} (s : StrategyProfile V) : Prop :=
  ∀ u : V, u ∉ s u

/-- The undirected network created by a strategy profile: an edge `{u, v}` is present iff
`u ≠ v` and at least one of `u` or `v` purchases it. -/
def createdGraph {V : Type*} (s : StrategyProfile V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (v ∈ s u ∨ u ∈ s v)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- The closed 2-neighborhood of vertex `u` in `G`: all vertices at hop-distance at most 2. -/
noncomputable def twoNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v = u ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v)

/-- The individual cost of agent `u` under edge price `α`: edge cost plus number of agents
outside `u`'s 2-neighborhood. -/
noncomputable def agentCost {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (s : StrategyProfile V) (u : V) : ℝ :=
  α * ((s u).card : ℝ) + ((Finset.univ \ twoNeighborhood (createdGraph s) u).card : ℝ)

/-- The social cost of a strategy profile: sum of all agents' individual costs. -/
noncomputable def socialCost {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (s : StrategyProfile V) : ℝ :=
  ∑ u : V, agentCost α s u

/-- A valid strategy profile is a Pure Nash Equilibrium (NE) if no single agent can strictly
reduce her cost by changing her strategy to any subset of other agents. -/
def IsPureNE {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (s : StrategyProfile V) : Prop :=
  IsValidProfile s ∧
  ∀ (u : V) (S' : Finset V), u ∉ S' →
    agentCost α s u ≤ agentCost α (Function.update s u S') u

/-- A valid strategy profile is a strict Pure Nash Equilibrium if every nontrivial unilateral
deviation strictly increases the deviating agent's cost (zero tie-breaking dependence). -/
def IsStrictPureNE {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (s : StrategyProfile V) : Prop :=
  IsValidProfile s ∧
  ∀ (u : V) (S' : Finset V), u ∉ S' → S' ≠ s u →
    agentCost α s u < agentCost α (Function.update s u S') u

/-- A graph has diameter at most 2 if every vertex's 2-neighborhood is the whole vertex set. -/
def HasDiamLeTwo {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ u : V, twoNeighborhood G u = Finset.univ

/-- A graph is empty if it has no edges. -/
def IsEmptyGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ¬ G.Adj u v

/-- A graph is a star if there exists a center adjacent to every other vertex and no other edges. -/
def IsStarGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V, ∀ u v : V, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)

/-- Agent `u` has in-degree 0 in `s` if no agent purchases an edge to `u`. -/
def hasNoIncoming {V : Type*} (s : StrategyProfile V) (u : V) : Prop :=
  ∀ v : V, u ∉ s v

/-- **Theorem 1 (Social Optimum).** For all $0 < \alpha \le n$, the star graph achieves the
minimum social cost $\alpha(n - 1)$ among all valid strategy profiles. -/
theorem star_social_optimum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (α : ℝ) (hα0 : 0 < α) (hαn : α ≤ (Fintype.card V : ℝ)) :
    (∀ s : StrategyProfile V, IsValidProfile s →
      α * ((Fintype.card V : ℝ) - 1) ≤ socialCost α s) ∧
    (∃ s : StrategyProfile V, IsValidProfile s ∧ IsStarGraph (createdGraph s) ∧
      socialCost α s = α * ((Fintype.card V : ℝ) - 1)) := by
  sorry

/-- **Theorem 2 (Connected-or-Empty Dichotomy).** Every Pure NE induces either a connected
graph or the empty graph. -/
theorem connected_or_empty_of_isPureNE {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {α : ℝ} (hα : 0 < α) {s : StrategyProfile V} (hNE : IsPureNE α s) :
    (createdGraph s).Connected ∨ IsEmptyGraph (createdGraph s) := by
  sorry

/-- **Theorem 3 (Zero-Indegree Diameter-2 Obstruction).** In any connected Pure NE, any two
agents with in-degree 0 lie within hop-distance 2 of each other. -/
theorem zero_indegree_dist_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {α : ℝ} (hα : 0 < α) {s : StrategyProfile V}
    (hNE : IsPureNE α s) (hConn : (createdGraph s).Connected)
    {u v : V} (hu : hasNoIncoming s u) (hv : hasNoIncoming s v) :
    v ∈ twoNeighborhood (createdGraph s) u := by
  sorry

/-- **Theorem 4 (Existential Exponential PoA Lower Bound for Prime-Power Sizes).**
For every finite field `K` with `q = |K| ≥ 5` and every `0 < α ≤ q - 1`, there exists a
connected, diameter-2 Pure NE on `n = q² + q + 1` agents with outdegrees satisfying
`2 * |S u| ≤ q + 2` and social cost at least `((q + 1) / 2) * α * (n - 1)`.
(The Solution constructs the witness via a balanced orientation of the Erdős–Rényi polarity
graph `G_q`; this statement asserts existence with the listed properties.) -/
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
      (((q : ℝ) + 1) / 2) * (α * ((q ^ 2 + q : ℕ) : ℝ)) ≤ socialCost α s := by
  sorry

/-- **Theorem 5 (Existential Strict Pure NE PoA Lower Bound).** For every finite field `K`
with `q = |K| ≥ 7` and every `0 < α < q - 1`, there exists a connected, diameter-2 strict
Pure NE on `n = q² + q + 1` agents (unique best response for every agent, independent of
tie-breaking) with social cost at least `((q + 1) / 2) * α * (n - 1)`.
(The Solution constructs the witness via a balanced orientation of `G_q`; this statement
asserts existence with the listed properties and does not assert an outdegree bound.) -/
theorem polarity_graph_strict_ne
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : 7 ≤ Fintype.card K)
    {α : ℝ} (hα0 : 0 < α) (hα : α < (Fintype.card K : ℝ) - 1) :
    let q := Fintype.card K
    ∃ s : StrategyProfile (Fin (q ^ 2 + q + 1)),
      IsStrictPureNE α s ∧
      (createdGraph s).Connected ∧
      HasDiamLeTwo (createdGraph s) ∧
      (((q : ℝ) + 1) / 2) * (α * ((q ^ 2 + q : ℕ) : ℝ)) ≤ socialCost α s := by
  sorry

/-- **Theorem 6 (Arbitrarily Large $\Omega(\sqrt{n})$ PoA for Every Fixed $\alpha > 0$).**
For every edge cost `α > 0` and every bound `M`, there exist `n ≥ 2` and a connected diameter-2
strict Pure NE on `Fin n` with PoA ratio at least `√(n - 1) / 2 ≥ M`. -/
theorem exists_large_poa_ne_for_all_alpha
    {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ (n : ℕ) (s : StrategyProfile (Fin n)),
      2 ≤ n ∧
      IsStrictPureNE α s ∧
      (createdGraph s).Connected ∧
      HasDiamLeTwo (createdGraph s) ∧
      M ≤ Real.sqrt ((n : ℝ) - 1) / 2 ∧
      (Real.sqrt ((n : ℝ) - 1) / 2) * (α * ((n : ℝ) - 1)) ≤ socialCost α s := by
  sorry

/-- **Theorem 7 (Matching $O(\sqrt{n \log n})$ Upper Bound for Diameter-2 Pure NEs).**
Every diameter-2 Pure NE on `n ≥ 2` agents buys at most `3n √(n(1 + ln n))` edges and has
social cost at most `6 √(n(1 + ln n))` times the star optimum `α(n - 1)`. -/
theorem diam2_poa_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : 0 < α)
    {s : StrategyProfile V} (hNE : IsPureNE α s) (hDiam : HasDiamLeTwo (createdGraph s)) :
    (∑ u : V, ((s u).card : ℝ)) ≤
      3 * (Fintype.card V : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) * (1 + Real.log (Fintype.card V : ℝ))) ∧
    socialCost α s ≤
      6 * Real.sqrt ((Fintype.card V : ℝ) * (1 + Real.log (Fintype.card V : ℝ))) *
        (α * ((Fintype.card V : ℝ) - 1)) := by
  sorry

/-- **Theorem 8 (Tree Conjecture Analogue — Upper Bound).** For all `n ≥ 3` and all
`α > (n - 1) / 2`, every Pure NE of 2-NMG induces either a star graph or the empty graph. -/
theorem tree_conjecture_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) {α : ℝ} (hα : ((Fintype.card V : ℝ) - 1) / 2 < α)
    {s : StrategyProfile V} (hNE : IsPureNE α s) :
    IsStarGraph (createdGraph s) ∨ IsEmptyGraph (createdGraph s) := by
  sorry

/-- **Theorem 9 (Tree Conjecture Analogue — Linear Lower Bound Along `n = 3r + 3`).**
For every `r ≥ 3`, there exists a connected Pure NE on `n = 3r + 3` agents at
`α = r = (n - 3) / 3` that is neither a star graph nor the empty graph. -/
theorem tree_conjecture_lower_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ s : StrategyProfile (Fin (3 * r + 3)),
      IsPureNE (r : ℝ) s ∧
      (createdGraph s).Connected ∧
      ¬ IsStarGraph (createdGraph s) ∧
      ¬ IsEmptyGraph (createdGraph s) := by
  sorry

end TwoNMG
