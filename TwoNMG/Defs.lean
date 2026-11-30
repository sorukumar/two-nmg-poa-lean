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
# Core Definitions for the 2-Neighborhood Maximization Game (2-NMG)

Exact mirror of the specification in `Challenge.lean`, plus elementary helper lemmas on
2-neighborhoods, closed 1-neighborhoods, strategy updates, and individual/social costs.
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

/-- The closed 1-neighborhood of `u` in `G`. -/
noncomputable def closedNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v = u ∨ G.Adj u v)

/-- The open 1-neighborhood of `u` in `G`. -/
noncomputable def openNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.Adj u v)

@[simp]
lemma mem_twoNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} :
    v ∈ twoNeighborhood G u ↔ v = u ∨ G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  classical
  simp [twoNeighborhood]

@[simp]
lemma mem_closedNbr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} :
    v ∈ closedNbr G u ↔ v = u ∨ G.Adj u v := by
  classical
  simp [closedNbr]

@[simp]
lemma mem_openNbr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} :
    v ∈ openNbr G u ↔ G.Adj u v := by
  classical
  simp [openNbr]

lemma self_mem_twoNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) : u ∈ twoNeighborhood G u := by
  simp

lemma self_mem_closedNbr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) : u ∈ closedNbr G u := by
  simp

lemma twoNeighborhood_symm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (h : v ∈ twoNeighborhood G u) :
    u ∈ twoNeighborhood G v := by
  rw [mem_twoNeighborhood] at h ⊢
  rcases h with rfl | hadj | ⟨w, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hadj.symm)
  · exact Or.inr (Or.inr ⟨w, h2.symm, h1.symm⟩)

lemma reachable_of_mem_twoNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (h : v ∈ twoNeighborhood G u) :
    G.Reachable u v := by
  rw [mem_twoNeighborhood] at h
  rcases h with rfl | hadj | ⟨w, h1, h2⟩
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact h1.reachable.trans h2.reachable

lemma connected_of_hasDiamLeTwo {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (h : HasDiamLeTwo G) : G.Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  apply reachable_of_mem_twoNeighborhood
  rw [h u]
  exact Finset.mem_univ v

lemma closedNbr_card_eq_openNbr_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u : V) :
    (closedNbr G u).card = (openNbr G u).card + 1 := by
  have hdisj : u ∉ openNbr G u := by simp
  have heq : closedNbr G u = insert u (openNbr G u) := by
    ext v
    simp
  rw [heq, Finset.card_insert_of_notMem hdisj]

lemma card_sdiff_univ {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (Finset.univ \ S).card + S.card = Fintype.card V := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simpa using h

lemma createdGraph_update_adj_of_ne {V : Type*} [DecidableEq V]
    (s : StrategyProfile V) (u : V) (S' : Finset V) {x y : V}
    (hx : x ≠ u) (hy : y ≠ u) :
    (createdGraph (Function.update s u S')).Adj x y ↔ (createdGraph s).Adj x y := by
  simp [createdGraph, Function.update, hx, hy]

lemma createdGraph_adj_of_mem {V : Type*} {s : StrategyProfile V} (hValid : IsValidProfile s)
    {u v : V} (hv : v ∈ s u) : (createdGraph s).Adj u v := by
  refine ⟨?_, Or.inl hv⟩
  rintro rfl
  exact hValid u hv

lemma socialCost_eq_of_hasDiamLeTwo {V : Type*} [Fintype V] [DecidableEq V]
    (α : ℝ) (s : StrategyProfile V) (hDiam : HasDiamLeTwo (createdGraph s)) :
    socialCost α s = α * (∑ u : V, ((s u).card : ℝ)) := by
  unfold socialCost agentCost
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hDiam u]
  simp

/-- Transport a strategy profile across an equivalence `e : V ≃ W`. -/
def mapProfile {V W : Type*} [DecidableEq W] (e : V ≃ W) (s : StrategyProfile V) :
    StrategyProfile W :=
  fun w => (s (e.symm w)).map e.toEmbedding

lemma mapProfile_isValid {V W : Type*} [DecidableEq W] (e : V ≃ W)
    {s : StrategyProfile V} (hValid : IsValidProfile s) :
    IsValidProfile (mapProfile e s) := by
  intro w hw
  simp only [mapProfile, Finset.mem_map, Equiv.coe_toEmbedding] at hw
  rcases hw with ⟨u, hu, heu⟩
  have h1 : e.symm w = u := by
    rw [← heu, Equiv.symm_apply_apply]
  rw [h1] at hu
  exact hValid u hu

lemma createdGraph_mapProfile_adj {V W : Type*} [DecidableEq W] (e : V ≃ W)
    (s : StrategyProfile V) (x y : W) :
    (createdGraph (mapProfile e s)).Adj x y ↔
      (createdGraph s).Adj (e.symm x) (e.symm y) := by
  simp only [createdGraph, mapProfile, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hne, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
    · refine ⟨fun h => hne (by simpa using congrArg e h), Or.inl ?_⟩
      simpa using ha
    · refine ⟨fun h => hne (by simpa using congrArg e h), Or.inr ?_⟩
      simpa using ha
  · rintro ⟨hne, h | h⟩
    · exact ⟨fun hxy => hne (congrArg e.symm hxy), Or.inl ⟨e.symm y, h, e.apply_symm_apply y⟩⟩
    · exact ⟨fun hxy => hne (congrArg e.symm hxy), Or.inr ⟨e.symm x, h, e.apply_symm_apply x⟩⟩

lemma twoNeighborhood_mapProfile {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (s : StrategyProfile V) (w : W) :
    twoNeighborhood (createdGraph (mapProfile e s)) w =
      (twoNeighborhood (createdGraph s) (e.symm w)).map e.toEmbedding := by
  ext z
  simp only [mem_twoNeighborhood, Finset.mem_map, Equiv.coe_toEmbedding,
    createdGraph_mapProfile_adj]
  constructor
  · rintro (rfl | hadj | ⟨t, h1, h2⟩)
    · exact ⟨e.symm z, Or.inl rfl, e.apply_symm_apply z⟩
    · exact ⟨e.symm z, Or.inr (Or.inl hadj), e.apply_symm_apply z⟩
    · exact ⟨e.symm z, Or.inr (Or.inr ⟨e.symm t, h1, h2⟩), e.apply_symm_apply z⟩
  · rintro ⟨a, ha, rfl⟩
    simp only [Equiv.symm_apply_apply] at ha ⊢
    rcases ha with rfl | hadj | ⟨t, h1, h2⟩
    · exact Or.inl (e.apply_symm_apply w)
    · exact Or.inr (Or.inl hadj)
    · refine Or.inr (Or.inr ⟨e t, ?_, ?_⟩)
      · simpa using h1
      · simpa using h2

lemma agentCost_mapProfile {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (α : ℝ) (s : StrategyProfile V) (w : W) :
    agentCost α (mapProfile e s) w = agentCost α s (e.symm w) := by
  unfold agentCost
  have h1 : (mapProfile e s w).card = (s (e.symm w)).card := by
    simp [mapProfile]
  have h2 : (Finset.univ \ twoNeighborhood (createdGraph (mapProfile e s)) w).card =
      (Finset.univ \ twoNeighborhood (createdGraph s) (e.symm w)).card := by
    have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.symm
    have hA := card_sdiff_univ (twoNeighborhood (createdGraph (mapProfile e s)) w)
    have hB := card_sdiff_univ (twoNeighborhood (createdGraph s) (e.symm w))
    have hN : (twoNeighborhood (createdGraph (mapProfile e s)) w).card =
        (twoNeighborhood (createdGraph s) (e.symm w)).card := by
      rw [twoNeighborhood_mapProfile, Finset.card_map]
    omega
  rw [h1, h2]

lemma socialCost_mapProfile {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (α : ℝ) (s : StrategyProfile V) :
    socialCost α (mapProfile e s) = socialCost α s := by
  unfold socialCost
  simp_rw [agentCost_mapProfile]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma mapProfile_update {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (s : StrategyProfile V) (w : W) (S' : Finset W) :
    Function.update (mapProfile e s) w S' =
      mapProfile e (Function.update s (e.symm w) (S'.map e.symm.toEmbedding)) := by
  funext z
  by_cases hzw : z = w
  · subst hzw
    simp only [Function.update_self, mapProfile]
    ext y
    simp
  · have hne : e.symm z ≠ e.symm w := fun h => hzw (e.symm.injective h)
    simp [Function.update, hzw, hne, mapProfile]

lemma mapProfile_isPureNE {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) {α : ℝ} {s : StrategyProfile V}
    (hNE : IsPureNE α s) : IsPureNE α (mapProfile e s) := by
  refine ⟨mapProfile_isValid e hNE.1, fun w S' hw => ?_⟩
  rw [mapProfile_update, agentCost_mapProfile, agentCost_mapProfile]
  apply hNE.2 (e.symm w) (S'.map e.symm.toEmbedding)
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
  intro y hy hyw
  exact hw (by rwa [← e.symm.injective hyw])

lemma mapProfile_isStrictPureNE {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) {α : ℝ} {s : StrategyProfile V}
    (hNE : IsStrictPureNE α s) : IsStrictPureNE α (mapProfile e s) := by
  refine ⟨mapProfile_isValid e hNE.1, fun w S' hw hne => ?_⟩
  rw [mapProfile_update, agentCost_mapProfile, agentCost_mapProfile]
  apply hNE.2 (e.symm w) (S'.map e.symm.toEmbedding)
  · simp only [Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
    intro y hy hyw
    exact hw (by rwa [← e.symm.injective hyw])
  · intro heq
    apply hne
    ext y
    have h1 := Finset.ext_iff.mp heq (e.symm y)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at h1
    simp only [mapProfile, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hy
      have : e.symm y ∈ s (e.symm w) := h1.mp ⟨y, hy, rfl⟩
      exact ⟨e.symm y, this, e.apply_symm_apply y⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' : e.symm (e a) ∈ s (e.symm w) := by simpa using ha
      rcases h1.mpr ha' with ⟨b, hb, hba⟩
      have : b = e a := e.symm.injective hba
      rwa [← this]

lemma mapProfile_connected {V W : Type*} [DecidableEq W] (e : V ≃ W)
    {s : StrategyProfile V} (hConn : (createdGraph s).Connected) :
    (createdGraph (mapProfile e s)).Connected := by
  have : Nonempty W := ⟨e hConn.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hreach := hConn (e.symm x) (e.symm y)
  rcases hreach with ⟨p⟩
  refine ⟨(p.map ({ toFun := e, map_rel' := fun {a b} hab => by rw [createdGraph_mapProfile_adj]; simpa using hab } : createdGraph s →g createdGraph (mapProfile e s))).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

lemma mapProfile_hasDiamLeTwo {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) {s : StrategyProfile V}
    (hDiam : HasDiamLeTwo (createdGraph s)) :
    HasDiamLeTwo (createdGraph (mapProfile e s)) := by
  intro w
  rw [twoNeighborhood_mapProfile, hDiam (e.symm w)]
  ext z
  simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
  exact ⟨e.symm z, e.apply_symm_apply z⟩

lemma mapProfile_not_isStar {V W : Type*} [DecidableEq W] (e : V ≃ W)
    {s : StrategyProfile V} (h : ¬ IsStarGraph (createdGraph s)) :
    ¬ IsStarGraph (createdGraph (mapProfile e s)) := by
  rintro ⟨c, hc⟩
  apply h
  refine ⟨e.symm c, fun u v => ?_⟩
  have h1 := hc (e u) (e v)
  rw [createdGraph_mapProfile_adj] at h1
  simpa [Equiv.eq_symm_apply] using h1

lemma mapProfile_not_isEmpty {V W : Type*} [DecidableEq W] (e : V ≃ W)
    {s : StrategyProfile V} (h : ¬ IsEmptyGraph (createdGraph s)) :
    ¬ IsEmptyGraph (createdGraph (mapProfile e s)) := by
  intro hemp
  apply h
  intro u v huv
  apply hemp (e u) (e v)
  rw [createdGraph_mapProfile_adj]
  simpa using huv

end TwoNMG
