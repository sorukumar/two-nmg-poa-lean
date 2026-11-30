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
import Mathlib.Tactic

/-!
# Balanced Orientation of Finite Simple Graphs

Proves that every finite simple graph `G` admits an edge-disjoint orientation `s` such that
`2 * (s u).card ≤ (openNbr G u).card + 1` for every vertex `u` (i.e., `|outdeg u - indeg u| ≤ 1`).
The proof minimizes the quadratic imbalance potential `Ψ(s) = ∑ u, (outdeg u - indeg u)^2`
and reverses a maximal edge-simple directed trail from any vertex with `outdeg ≥ indeg + 2`.
-/

@[expose] public section

namespace TwoNMG

/-- A strategy profile `s` is a (disjoint-ownership) orientation of `G`. -/
def IsOrientation {V : Type*} (G : SimpleGraph V) (s : StrategyProfile V) : Prop :=
  IsValidProfile s ∧ createdGraph s = G ∧ ∀ u v : V, v ∈ s u → u ∉ s v

/-- The set of in-neighbors of `u` under `s`. -/
noncomputable def inNbr {V : Type*} [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => u ∈ s v)

@[simp]
lemma mem_inNbr {V : Type*} [Fintype V] [DecidableEq V]
    {s : StrategyProfile V} {u v : V} : v ∈ inNbr s u ↔ u ∈ s v := by
  classical
  simp [inNbr]

lemma out_add_in_eq_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : StrategyProfile V} (hO : IsOrientation G s) (u : V) :
    (s u).card + (inNbr s u).card = (openNbr G u).card := by
  have hdisj : Disjoint (s u) (inNbr s u) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_inNbr] at hv2
    exact hO.2.2 u v hv1 hv2
  have hunion : s u ∪ inNbr s u = openNbr G u := by
    ext v
    simp only [Finset.mem_union, mem_inNbr, mem_openNbr]
    rw [← hO.2.1]
    simp only [createdGraph]
    constructor
    · rintro (h | h)
      · exact ⟨fun heq => hO.1 u (heq ▸ h), Or.inl h⟩
      · exact ⟨fun heq => hO.1 v (heq ▸ h), Or.inr h⟩
    · rintro ⟨_, h⟩
      exact h
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Every finite simple graph has at least one orientation (by orienting from smaller to larger
index under `Fintype.equivFin`). -/
private lemma exists_orientation {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ s : StrategyProfile V, IsOrientation G s := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let s : StrategyProfile V := fun u => (openNbr G u).filter (fun v => e u < e v)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro u hu
    simp [s] at hu
  · ext u v
    simp only [createdGraph, s, Finset.mem_filter, mem_openNbr]
    constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact h
      · exact h.symm
    · intro huv
      refine ⟨huv.ne, ?_⟩
      rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
      · exact Or.inl ⟨huv, hlt⟩
      · exact absurd (e.injective heq) huv.ne
      · exact Or.inr ⟨huv.symm, hgt⟩
  · intro u v h1 h2
    simp only [s, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2

/-- Signed degree imbalance `outdeg u - indeg u`. -/
private noncomputable def imbalance {V : Type*} [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) (u : V) : ℤ :=
  ((s u).card : ℤ) - ((inNbr s u).card : ℤ)

/-- Quadratic imbalance potential `∑ u, (outdeg u - indeg u)^2`. -/
private noncomputable def potential {V : Type*} [Fintype V] [DecidableEq V]
    (s : StrategyProfile V) : ℤ :=
  ∑ u : V, (imbalance s u) ^ 2

/-- Flip a single directed arc `a → b` (replacing `b ∈ s a` by `a ∈ s b`). -/
private def flipArc {V : Type*} [DecidableEq V]
    (s : StrategyProfile V) (a b : V) : StrategyProfile V :=
  Function.update (Function.update s a ((s a).erase b)) b (insert a (s b))

private lemma flipArc_isOrientation {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s : StrategyProfile V} (hO : IsOrientation G s)
    {a b : V} (hab : b ∈ s a) :
    IsOrientation G (flipArc s a b) := by
  have hne : a ≠ b := fun h => hO.1 a (h ▸ hab)
  have hba : a ∉ s b := hO.2.2 a b hab
  have hf_a : flipArc s a b a = (s a).erase b := by
    simp [flipArc, Function.update, hne]
  have hf_b : flipArc s a b b = insert a (s b) := by
    simp [flipArc]
  have hf_other : ∀ x : V, x ≠ a → x ≠ b → flipArc s a b x = s x := by
    intro x hxa hxb
    simp [flipArc, Function.update, hxa, hxb]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    by_cases hua : u = a
    · subst u; rw [hf_a] at hu; exact hO.1 a (Finset.mem_of_mem_erase hu)
    · by_cases hub : u = b
      · subst u; rw [hf_b] at hu
        simp only [Finset.mem_insert] at hu
        rcases hu with hba' | hmem
        · exact hne hba'.symm
        · exact hO.1 b hmem
      · rw [hf_other u hua hub] at hu; exact hO.1 u hu
  · rw [← hO.2.1]
    ext x y
    simp only [createdGraph]
    constructor
    · rintro ⟨hxy, h1 | h2⟩
      · refine ⟨hxy, ?_⟩
        by_cases hxa : x = a
        · subst x; rw [hf_a] at h1; exact Or.inl (Finset.mem_of_mem_erase h1)
        · by_cases hxb : x = b
          · subst x; rw [hf_b] at h1
            rcases Finset.mem_insert.mp h1 with rfl | hmem
            · exact Or.inr hab
            · exact Or.inl hmem
          · rw [hf_other x hxa hxb] at h1; exact Or.inl h1
      · refine ⟨hxy, ?_⟩
        by_cases hya : y = a
        · subst y; rw [hf_a] at h2; exact Or.inr (Finset.mem_of_mem_erase h2)
        · by_cases hyb : y = b
          · subst y; rw [hf_b] at h2
            rcases Finset.mem_insert.mp h2 with rfl | hmem
            · exact Or.inl hab
            · exact Or.inr hmem
          · rw [hf_other y hya hyb] at h2; exact Or.inr h2
    · rintro ⟨hxy, h1 | h2⟩
      · refine ⟨hxy, ?_⟩
        by_cases hxa : x = a
        · subst x
          by_cases hyb : y = b
          · subst y; exact Or.inr (by rw [hf_b]; exact Finset.mem_insert_self _ _)
          · exact Or.inl (by rw [hf_a]; exact Finset.mem_erase.mpr ⟨hyb, h1⟩)
        · by_cases hxb : x = b
          · subst x; exact Or.inl (by rw [hf_b]; exact Finset.mem_insert_of_mem h1)
          · exact Or.inl (by rw [hf_other x hxa hxb]; exact h1)
      · refine ⟨hxy, ?_⟩
        by_cases hya : y = a
        · subst y
          by_cases hxb : x = b
          · subst x; exact Or.inl (by rw [hf_b]; exact Finset.mem_insert_self _ _)
          · exact Or.inr (by rw [hf_a]; exact Finset.mem_erase.mpr ⟨hxb, h2⟩)
        · by_cases hyb : y = b
          · subst y; exact Or.inr (by rw [hf_b]; exact Finset.mem_insert_of_mem h2)
          · exact Or.inr (by rw [hf_other y hya hyb]; exact h2)
  · intro u v h1 h2
    by_cases hua : u = a
    · subst u
      rw [hf_a] at h1
      have hvb : v ≠ b := (Finset.mem_erase.mp h1).1
      have hvsa : v ∈ s a := Finset.mem_of_mem_erase h1
      have hva : v ≠ a := fun h => hO.1 a (h ▸ hvsa)
      rw [hf_other v hva hvb] at h2
      exact hO.2.2 a v hvsa h2
    · by_cases hub : u = b
      · subst u
        rw [hf_b] at h1
        rcases Finset.mem_insert.mp h1 with rfl | hmem
        · rw [hf_a] at h2; exact (Finset.mem_erase.mp h2).1 rfl
        · have hva : v ≠ a := fun h => hba (h ▸ hmem)
          have hvb : v ≠ b := fun h => hO.1 b (h ▸ hmem)
          rw [hf_other v hva hvb] at h2
          exact hO.2.2 b v hmem h2
      · rw [hf_other u hua hub] at h1
        by_cases hva : v = a
        · subst v; rw [hf_a] at h2; exact hO.2.2 u a h1 (Finset.mem_of_mem_erase h2)
        · by_cases hvb : v = b
          · subst v; rw [hf_b] at h2
            rcases Finset.mem_insert.mp h2 with rfl | hmem
            · exact hua rfl
            · exact hO.2.2 u b h1 hmem
          · rw [hf_other v hva hvb] at h2
            exact hO.2.2 u v h1 h2

private lemma flipArc_imbalance {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : StrategyProfile V} (hO : IsOrientation G s)
    {a b : V} (hab : b ∈ s a) (x : V) :
    imbalance (flipArc s a b) x =
      imbalance s x - (if x = a then 2 else 0) + (if x = b then 2 else 0) := by
  have hne : a ≠ b := fun h => hO.1 a (h ▸ hab)
  have hba : a ∉ s b := hO.2.2 a b hab
  have hf_a : flipArc s a b a = (s a).erase b := by simp [flipArc, Function.update, hne]
  have hf_b : flipArc s a b b = insert a (s b) := by simp [flipArc]
  have hf_other : ∀ y : V, y ≠ a → y ≠ b → flipArc s a b y = s y := by
    intro y hya hyb; simp [flipArc, Function.update, hya, hyb]
  -- Compute inNbr of x in flipArc s a b
  have hin_a : inNbr (flipArc s a b) a = insert b (inNbr s a) := by
    ext y
    simp only [mem_inNbr, Finset.mem_insert]
    by_cases hya : y = a
    · subst y
      rw [hf_a]
      simp [hne, hO.1 a]
    · by_cases hyb : y = b
      · subst y; rw [hf_b]; simp
      · rw [hf_other y hya hyb]; simp [hyb]
  have hin_b : inNbr (flipArc s a b) b = (inNbr s b).erase a := by
    ext y
    simp only [mem_inNbr, Finset.mem_erase]
    by_cases hya : y = a
    · subst y; rw [hf_a]; simp
    · by_cases hyb : y = b
      · subst y; rw [hf_b]
        simp [hne.symm, hO.1 b]
      · rw [hf_other y hya hyb]; simp [hya]
  have hin_other : ∀ y : V, y ≠ a → y ≠ b → inNbr (flipArc s a b) y = inNbr s y := by
    intro y hya hyb
    ext z
    simp only [mem_inNbr]
    by_cases hza : z = a
    · subst z; rw [hf_a]; simp [hyb]
    · by_cases hzb : z = b
      · subst z; rw [hf_b]; simp [hya]
      · rw [hf_other z hza hzb]
  by_cases hxa : x = a
  · subst x
    have hxb : a ≠ b := hne
    have h1 : ((flipArc s a b a).card : ℤ) + 1 = ((s a).card : ℤ) := by
      rw [hf_a]; exact_mod_cast Finset.card_erase_add_one hab
    have h2 : ((inNbr (flipArc s a b) a).card : ℤ) = ((inNbr s a).card : ℤ) + 1 := by
      rw [hin_a]; exact_mod_cast Finset.card_insert_of_notMem (by simp [hba])
    simp [imbalance, hxb]; omega
  · by_cases hxb : x = b
    · subst x
      have h1 : ((flipArc s a b b).card : ℤ) = ((s b).card : ℤ) + 1 := by
        rw [hf_b]; exact_mod_cast Finset.card_insert_of_notMem hba
      have h2 : ((inNbr (flipArc s a b) b).card : ℤ) + 1 = ((inNbr s b).card : ℤ) := by
        rw [hin_b]; exact_mod_cast Finset.card_erase_add_one (by simp [hab])
      simp [imbalance, hxa]; omega
    · simp [imbalance, hxa, hxb, hf_other x hxa hxb, hin_other x hxa hxb]

/-- A valid edge-simple directed trail from `u₀` to `v` in `s`. -/
private def IsDirTrail {V : Type*} (s : StrategyProfile V) :
    V → List (V × V) → V → Prop
  | u₀, [], v => u₀ = v
  | u₀, (a, b) :: rest, v =>
      a = u₀ ∧ b ∈ s a ∧ (a, b) ∉ rest ∧ IsDirTrail s b rest v

private lemma isDirTrail_nodup {V : Type*} {s : StrategyProfile V}
    {u₀ v : V} {arcs : List (V × V)} (ht : IsDirTrail s u₀ arcs v) :
    arcs.Nodup := by
  induction arcs generalizing u₀ with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rcases ht with ⟨_, _, hnot, hrest⟩
    exact List.nodup_cons.mpr ⟨hnot, ih hrest⟩

private lemma isDirTrail_mem_s {V : Type*} {s : StrategyProfile V}
    {u₀ v : V} {arcs : List (V × V)} (ht : IsDirTrail s u₀ arcs v) :
    ∀ e ∈ arcs, e.2 ∈ s e.1 := by
  induction arcs generalizing u₀ with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rcases ht with ⟨_, hab, _, hrest⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab
    · exact ih hrest x hx'

private lemma isDirTrail_append_single {V : Type*} {s : StrategyProfile V}
    {u₀ v w : V} {arcs : List (V × V)} (ht : IsDirTrail s u₀ arcs v)
    (hvw : w ∈ s v) (hnot : (v, w) ∉ arcs) :
    IsDirTrail s u₀ (arcs ++ [(v, w)]) w := by
  induction arcs generalizing u₀ with
  | nil =>
    cases ht
    exact ⟨rfl, hvw, by simp, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rcases ht with ⟨ha, hab, hnot_e, hrest⟩
    have hne : (a, b) ≠ (v, w) := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_rest : (v, w) ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
    refine ⟨ha, hab, ?_, ih hrest hnot_rest⟩
    intro hmem; rcases List.mem_append.mp hmem with h1 | h2
    · exact hnot_e h1
    · exact hne (List.mem_singleton.mp h2)

/-- Arc incidence balance along a directed trail: outgoing minus incoming count at `x`. -/
private lemma trail_out_in_balance {V : Type*} [DecidableEq V]
    {s : StrategyProfile V} {u₀ v : V} {arcs : List (V × V)}
    (ht : IsDirTrail s u₀ arcs v) (x : V) :
    ((arcs.countP (fun e => e.1 = x) : ℤ) - (arcs.countP (fun e => e.2 = x) : ℤ)) =
      (if x = u₀ then 1 else 0) - (if x = v then 1 else 0) := by
  induction arcs generalizing u₀ with
  | nil =>
    cases ht
    simp
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rcases ht with ⟨rfl, _, _, hrest⟩
    have hih := ih hrest
    simp only [List.countP_cons]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxv : x = v <;>
      simp [hxa, hxb, hxv, eq_comm] at hih ⊢ <;> omega

/-- Reversing all arcs of an edge-simple directed trail preserves `IsOrientation G`
and shifts `imbalance` by `-2` at `u₀` and `+2` at `v`. -/
private lemma flipTrail_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : StrategyProfile V} (hO : IsOrientation G s)
    {u₀ v : V} {arcs : List (V × V)} (ht : IsDirTrail s u₀ arcs v) :
    ∃ s' : StrategyProfile V, IsOrientation G s' ∧
      ∀ x : V, imbalance s' x =
        imbalance s x - (if x = u₀ then 2 else 0) + (if x = v then 2 else 0) := by
  induction arcs generalizing s u₀ with
  | nil =>
    cases ht
    refine ⟨s, hO, fun x => ?_⟩
    by_cases h : x = v <;> simp [h]
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    rcases ht with ⟨rfl, hab, hnot, hrest⟩
    let s₁ := flipArc s a b
    have hO₁ : IsOrientation G s₁ := flipArc_isOrientation hO hab
    -- Every arc in `rest` is still present in `s₁`!
    have hrest₁ : IsDirTrail s₁ b rest v := by
      have hkeep : ∀ {p q : V} {L : List (V × V)},
          IsDirTrail s p L q → (a, b) ∉ L → IsDirTrail s₁ p L q := by
        intro p q L hL hLnot
        induction L generalizing p with
        | nil => exact hL
        | cons e' r' ihL =>
          rcases e' with ⟨c, d⟩
          rcases hL with ⟨rfl, hcd, hnot', hr'⟩
          have hne_ab : (c, d) ≠ (a, b) := fun h => hLnot (h ▸ List.mem_cons_self)
          have hcd₁ : d ∈ s₁ c := by
            have hne_ab_v : a ≠ b := fun h => hO.1 a (h ▸ hab)
            by_cases hca : c = a
            · subst c
              have hdb : d ≠ b := fun h => hne_ab (by simp [h])
              simp [s₁, flipArc, Function.update, hne_ab_v, hdb, hcd]
            · by_cases hcb : c = b
              · subst c
                simp [s₁, flipArc, hcd]
              · simp [s₁, flipArc, Function.update, hca, hcb, hcd]
          exact ⟨rfl, hcd₁, hnot', ihL hr' (fun h => hLnot (List.mem_cons_of_mem _ h))⟩
      exact hkeep hrest hnot
    rcases ih hO₁ hrest₁ with ⟨s', hO', himb'⟩
    refine ⟨s', hO', fun x => ?_⟩
    rw [himb' x, flipArc_imbalance hO hab x]
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxv : x = v <;>
      simp [hxa, hxb, hxv]

/-- Every finite simple graph admits a balanced orientation with `2 * |s u| ≤ deg(u) + 1`. -/
theorem exists_balanced_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ s : StrategyProfile V, IsOrientation G s ∧
      ∀ u : V, 2 * (s u).card ≤ (openNbr G u).card + 1 := by
  classical
  -- Minimize `potential s` over the finite nonempty subtype of orientations
  let Orient := {s : StrategyProfile V // IsOrientation G s}
  have hne : Nonempty Orient := by
    rcases exists_orientation G with ⟨s, hO⟩
    exact ⟨⟨s, hO⟩⟩
  have : Finite Orient := Subtype.finite
  rcases Finite.exists_min (fun x : Orient => potential x.1) with ⟨⟨s, hO⟩, hmin⟩
  refine ⟨s, hO, fun u₀ => ?_⟩
  have hdeg := out_add_in_eq_deg hO u₀
  by_contra hbad
  have himb_u₀ : 2 ≤ imbalance s u₀ := by
    unfold imbalance; omega
  -- Consider all lengths of directed trails starting at `u₀`
  let allArcs : Finset (V × V) := Finset.univ.filter (fun e => e.2 ∈ s e.1)
  have hlen_bound : ∀ (arcs : List (V × V)) (v : V),
      IsDirTrail s u₀ arcs v → arcs.length ≤ allArcs.card := by
    intro arcs v ht
    have hnd := isDirTrail_nodup ht
    have hsub : arcs.toFinset ⊆ allArcs := by
      intro e he
      rw [List.mem_toFinset] at he
      simp [allArcs, isDirTrail_mem_s ht e he]
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  -- Pick a trail of maximum length using Finset.exists_max_image on lengths ≤ allArcs.card
  let validLens : Finset ℕ := (Finset.range (allArcs.card + 1)).filter
    (fun k => ∃ (arcs : List (V × V)) (v : V), arcs.length = k ∧ IsDirTrail s u₀ arcs v)
  have h0_mem : 0 ∈ validLens := by
    simp only [validLens, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _, [], u₀, rfl, rfl⟩
  rcases Finset.exists_max_image validLens id ⟨0, h0_mem⟩ with ⟨kmax, hkmax_mem, hkmax⟩
  simp only [validLens, Finset.mem_filter, Finset.mem_range] at hkmax_mem
  rcases hkmax_mem.2 with ⟨arcs, v, hlen, ht⟩
  -- Maximality: NO unused outgoing arc from v exists
  have hmax_out : ∀ w ∈ s v, (v, w) ∈ arcs := by
    intro w hw
    by_contra hnot
    have ht' := isDirTrail_append_single ht hw hnot
    have hlen' : (arcs ++ [(v, w)]).length = kmax + 1 := by simp [hlen]
    have hle' : kmax + 1 ≤ allArcs.card := by
      rw [← hlen']; exact hlen_bound _ _ ht'
    have hmem' : kmax + 1 ∈ validLens := by
      simp only [validLens, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hle', arcs ++ [(v, w)], w, hlen', ht'⟩
    have hge := hkmax (kmax + 1) hmem'
    simp only [id_eq] at hge
    omega
  -- Count outgoing and incoming trail arcs at any vertex x
  have hcount_out_eq : (arcs.countP (fun e => e.1 = v)) = (s v).card := by
    have hnd := isDirTrail_nodup ht
    have heq : (arcs.filter (fun e => e.1 = v)).toFinset = (s v).image (fun w => (v, w)) := by
      ext ⟨a, b⟩
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hmem, rfl⟩
        exact ⟨b, isDirTrail_mem_s ht (a, b) hmem, rfl, rfl⟩
      · rintro ⟨w, hw, rfl, rfl⟩
        exact ⟨hmax_out w hw, rfl⟩
    rw [List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnd.filter _), heq, Finset.card_image_of_injective]
    intro x y h; exact (Prod.mk.inj h).2
  have hcount_in_le : ∀ x : V, arcs.countP (fun e => e.2 = x) ≤ (inNbr s x).card := by
    intro x
    have hnd := isDirTrail_nodup ht
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    have hsub : (arcs.filter (fun e => e.2 = x)).toFinset ⊆ (inNbr s x).image (fun a => (a, x)) := by
      intro ⟨a, b⟩ h
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h
      rcases h with ⟨hmem, rfl⟩
      simp only [Finset.mem_image, mem_inNbr]
      exact ⟨a, isDirTrail_mem_s ht (a, b) hmem, rfl⟩
    calc (arcs.filter (fun e => e.2 = x)).toFinset.card
        ≤ ((inNbr s x).image (fun a => (a, x))).card := Finset.card_le_card hsub
      _ = (inNbr s x).card := Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  -- Show v ≠ u₀ and imbalance s v ≤ -1
  have hbal_v := trail_out_in_balance ht v
  have hvu₀ : v ≠ u₀ := by
    rintro rfl
    simp at hbal_v
    have hle := hcount_in_le v
    rw [hcount_out_eq] at hbal_v
    unfold imbalance at himb_u₀
    omega
  have himb_v : imbalance s v ≤ -1 := by
    simp [hvu₀] at hbal_v
    have hle := hcount_in_le v
    rw [hcount_out_eq] at hbal_v
    unfold imbalance
    omega
  -- Flip the trail and get strictly smaller potential!
  rcases flipTrail_spec hO ht with ⟨s', hO', himb'⟩
  have hpot_lt : potential s' < potential s := by
    unfold potential
    have hsum_diff : ∑ x : V, ((imbalance s' x) ^ 2 - (imbalance s x) ^ 2) < 0 := by
      have hterm : ∀ x : V, x ≠ u₀ → x ≠ v →
          (imbalance s' x) ^ 2 - (imbalance s x) ^ 2 = 0 := by
        intro x hxu hxv
        rw [himb' x]; simp [hxu, hxv]
      have hu₀_term : (imbalance s' u₀) ^ 2 - (imbalance s u₀) ^ 2 ≤ -4 := by
        rw [himb' u₀]; simp [hvu₀.symm]
        nlinarith
      have hv_term : (imbalance s' v) ^ 2 - (imbalance s v) ^ 2 ≤ 0 := by
        rw [himb' v]; simp [hvu₀]
        nlinarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
      have hv_mem : v ∈ Finset.univ.erase u₀ := Finset.mem_erase.mpr ⟨hvu₀, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hv_mem]
      have hrest : ∑ x ∈ (Finset.univ.erase u₀).erase v,
          ((imbalance s' x) ^ 2 - (imbalance s x) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        have hxu : x ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        exact hterm x hxu hxv
      rw [hrest]
      linarith
    rw [Finset.sum_sub_distrib] at hsum_diff
    linarith
  have hge := hmin ⟨s', hO'⟩
  dsimp only at hge
  omega

end TwoNMG
