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
import TwoNMG.BalancedOrientation
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
# Exponential PoA Lower Bound via Erdős–Rényi Polarity Graphs

Proves Theorems 4, 5, and 6 from `Challenge.lean`:
- `polarity_graph_poa_lower_bound`: For every finite field `K` with `q = |K| ≥ 5` and
  `0 < α ≤ q - 1`, any balanced orientation of the Erdős–Rényi polarity graph `G_q` on
  `PG(2, K)` (`n = q² + q + 1`) is a connected, diameter-2 Pure NE with
  `socialCost α s ≥ ((q + 1) / 2) * (α * (n - 1))`.
- `polarity_graph_strict_ne`: For `q ≥ 7` and `0 < α < q - 1`, the same profile is a
  strict Pure NE (unique best response for every agent, zero tie-breaking dependence).
- `exists_large_poa_ne_for_all_alpha`: For every fixed `α > 0`, connected diameter-2
  strict Pure NEs achieve arbitrarily large `Ω(√n)` Price of Anarchy.
-/

@[expose] public section

namespace TwoNMG

/-! ### Explicit projective plane `PG(2, K)` and bilinear geometry -/

/-- Canonical representatives of points in the projective plane `PG(2, K)`:
`(1, x, y)`, `(0, 1, y)`, and `(0, 0, 1)`. -/
abbrev PG2 (K : Type*) := (K × K) ⊕ (K ⊕ Unit)

/-- The canonical homogeneous coordinate vector in `K^3` for a point of `PG(2, K)`. -/
def pgVec {K : Type*} [Zero K] [One K] : PG2 K → Fin 3 → K
  | Sum.inl (x, y) => ![1, x, y]
  | Sum.inr (Sum.inl y) => ![0, 1, y]
  | Sum.inr (Sum.inr ()) => ![0, 0, 1]

@[simp] lemma pgVec_inl_0 {K : Type*} [Zero K] [One K] (x y : K) : pgVec (Sum.inl (x, y)) 0 = 1 := rfl
@[simp] lemma pgVec_inl_1 {K : Type*} [Zero K] [One K] (x y : K) : pgVec (Sum.inl (x, y)) 1 = x := rfl
@[simp] lemma pgVec_inl_2 {K : Type*} [Zero K] [One K] (x y : K) : pgVec (Sum.inl (x, y)) 2 = y := rfl
@[simp] lemma pgVec_inrl_0 {K : Type*} [Zero K] [One K] (y : K) : pgVec (Sum.inr (Sum.inl y)) 0 = 0 := rfl
@[simp] lemma pgVec_inrl_1 {K : Type*} [Zero K] [One K] (y : K) : pgVec (Sum.inr (Sum.inl y)) 1 = 1 := rfl
@[simp] lemma pgVec_inrl_2 {K : Type*} [Zero K] [One K] (y : K) : pgVec (Sum.inr (Sum.inl y)) 2 = y := rfl
@[simp] lemma pgVec_inrr_0 {K : Type*} [Zero K] [One K] (u : Unit) : pgVec (Sum.inr (Sum.inr u) : PG2 K) 0 = 0 := rfl
@[simp] lemma pgVec_inrr_1 {K : Type*} [Zero K] [One K] (u : Unit) : pgVec (Sum.inr (Sum.inr u) : PG2 K) 1 = 0 := rfl
@[simp] lemma pgVec_inrr_2 {K : Type*} [Zero K] [One K] (u : Unit) : pgVec (Sum.inr (Sum.inr u) : PG2 K) 2 = 1 := rfl

/-- Standard dot product on `K^3`. -/
def dot3 {K : Type*} [Add K] [Mul K] (u v : Fin 3 → K) : K :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `K^3`. -/
def cross3 {K : Type*} [Sub K] [Mul K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

@[simp] lemma cross3_0 {K : Type*} [Sub K] [Mul K] (u v : Fin 3 → K) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma cross3_1 {K : Type*} [Sub K] [Mul K] (u v : Fin 3 → K) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma cross3_2 {K : Type*} [Sub K] [Mul K] (u v : Fin 3 → K) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Normalize a nonzero vector in `K^3` to its unique canonical representative in `PG2 K`. -/
def normPt {K : Type*} [Field K] [DecidableEq K] (w : Fin 3 → K) : PG2 K :=
  if w 0 ≠ 0 then Sum.inl (w 1 / w 0, w 2 / w 0)
  else if w 1 ≠ 0 then Sum.inr (Sum.inl (w 2 / w 1))
  else Sum.inr (Sum.inr ())

lemma card_PG2 (K : Type*) [Fintype K] :
    Fintype.card (PG2 K) = (Fintype.card K) ^ 2 + Fintype.card K + 1 := by
  simp only [PG2, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  ring

lemma dot3_comm {K : Type*} [CommRing K] (u v : Fin 3 → K) : dot3 u v = dot3 v u := by
  simp only [dot3]; ring

lemma dot3_smul_left {K : Type*} [CommRing K] (c : K) (u v : Fin 3 → K) :
    dot3 (c • u) v = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_smul_right {K : Type*} [CommRing K] (c : K) (u v : Fin 3 → K) :
    dot3 u (c • v) = c * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul]; ring

lemma dot3_add_left {K : Type*} [CommRing K] (u₁ u₂ v : Fin 3 → K) :
    dot3 (u₁ + u₂) v = dot3 u₁ v + dot3 u₂ v := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_add_right {K : Type*} [CommRing K] (u v₁ v₂ : Fin 3 → K) :
    dot3 u (v₁ + v₂) = dot3 u v₁ + dot3 u v₂ := by
  simp only [dot3, Pi.add_apply]; ring

lemma dot3_cross3_left {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    dot3 u (cross3 u v) = 0 := by
  simp only [dot3, cross3_0, cross3_1, cross3_2]; ring

lemma dot3_cross3_right {K : Type*} [CommRing K] (u v : Fin 3 → K) :
    dot3 v (cross3 u v) = 0 := by
  simp only [dot3, cross3_0, cross3_1, cross3_2]; ring

lemma pgVec_ne_zero {K : Type*} [Field K] (p : PG2 K) : pgVec p ≠ 0 := by
  rcases p with ⟨x, y⟩ | y | ⟨⟩
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 1; simp at this
  · intro h; have := congrFun h 2; simp at this

lemma exists_smul_normPt {K : Type*} [Field K] [DecidableEq K]
    {w : Fin 3 → K} (hw : w ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ w = c • pgVec (normPt w) := by
  by_cases h0 : w 0 ≠ 0
  · refine ⟨w 0, h0, ?_⟩
    ext i; fin_cases i <;> simp [normPt, h0, mul_div_cancel₀]
  · push Not at h0
    by_cases h1 : w 1 ≠ 0
    · refine ⟨w 1, h1, ?_⟩
      ext i; fin_cases i <;> simp [normPt, h0, h1, mul_div_cancel₀]
    · push Not at h1
      have h2 : w 2 ≠ 0 := by
        intro h2; apply hw; ext i; fin_cases i <;> simp [h0, h1, h2]
      refine ⟨w 2, h2, ?_⟩
      ext i; fin_cases i <;> simp [normPt, h0, h1]

lemma eq_of_smul_pgVec {K : Type*} [Field K]
    {p p' : PG2 K} {c : K} (hc : c ≠ 0) (h : pgVec p' = c • pgVec p) :
    p' = p := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rcases p with ⟨x, y⟩ | y | ⟨⟩ <;> rcases p' with ⟨x', y'⟩ | y' | ⟨⟩ <;>
    simp only [Pi.smul_apply, smul_eq_mul, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
      pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2, pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2,
      mul_one, mul_zero] at h0 h1 h2
  · have hc1 : c = 1 := h0.symm; subst hc1; simp_all
  · exact absurd h0.symm hc
  · exact absurd h0.symm hc
  · exact absurd h0 one_ne_zero
  · have hc1 : c = 1 := h1.symm; subst hc1; simp_all
  · exact absurd h1.symm hc
  · exact absurd h0 one_ne_zero
  · exact absurd h1 one_ne_zero
  · rfl

lemma cross3_pgVec_ne_zero {K : Type*} [Field K]
    {p p' : PG2 K} (hne : p ≠ p') :
    cross3 (pgVec p) (pgVec p') ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rcases p with ⟨x, y⟩ | y | ⟨⟩ <;> rcases p' with ⟨x', y'⟩ | y' | ⟨⟩ <;>
    simp only [cross3_0, cross3_1, cross3_2, Pi.zero_apply, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
      pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2, pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2,
      mul_one, one_mul, mul_zero, zero_mul, sub_zero, zero_sub] at h0 h1 h2
  · apply hne
    have hx : x = x' := by linear_combination -h2
    have hy : y = y' := by linear_combination h1
    simp [hx, hy]
  · exact one_ne_zero h2
  · exact one_ne_zero (neg_eq_zero.mp h1)
  · exact one_ne_zero (neg_eq_zero.mp h2)
  · apply hne
    have hy : y = y' := by linear_combination -h0
    simp [hy]
  · exact one_ne_zero h0
  · exact one_ne_zero h1
  · exact one_ne_zero (neg_eq_zero.mp h0)
  · exact hne rfl

/-- Unique polar intersection: any point orthogonal to two distinct points `p, p'`
equals `normPt (cross3 (pgVec p) (pgVec p'))`. -/
lemma eq_normPt_cross3_of_dot3_zero {K : Type*} [Field K] [DecidableEq K]
    {p p' r : PG2 K} (hne : p ≠ p')
    (h1 : dot3 (pgVec p) (pgVec r) = 0) (h2 : dot3 (pgVec p') (pgVec r) = 0) :
    r = normPt (cross3 (pgVec p) (pgVec p')) := by
  let u := pgVec p
  let v := pgVec p'
  let w := pgVec r
  let c := cross3 u v
  have hc_ne : c ≠ 0 := cross3_pgVec_ne_zero hne
  have hw_ne : w ≠ 0 := pgVec_ne_zero r
  have h01 : c 0 * w 1 = w 0 * c 1 := by
    simp only [c, cross3_0, cross3_1]
    simp only [dot3] at h1 h2
    linear_combination v 2 * h1 - u 2 * h2
  have h02 : c 0 * w 2 = w 0 * c 2 := by
    simp only [c, cross3_0, cross3_2]
    simp only [dot3] at h1 h2
    linear_combination -v 1 * h1 + u 1 * h2
  have h12 : c 1 * w 2 = w 1 * c 2 := by
    simp only [c, cross3_1, cross3_2]
    simp only [dot3] at h1 h2
    linear_combination v 0 * h1 - u 0 * h2
  have hex_i : ∃ i : Fin 3, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hc_ne; ext i; exact hall i
  rcases hex_i with ⟨i, hci⟩
  have hwi : w i ≠ 0 := by
    intro hwi0
    apply hw_ne
    ext j
    fin_cases i <;> fin_cases j <;> simp_all
  have hw_smul : w = (w i / c i) • c := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hci ⊢
    · field_simp [hci]
    · field_simp [hci]; linear_combination h01
    · field_simp [hci]; linear_combination h02
    · field_simp [hci]; linear_combination -h01
    · field_simp [hci]
    · field_simp [hci]; linear_combination h12
    · field_simp [hci]; linear_combination -h02
    · field_simp [hci]; linear_combination -h12
    · field_simp [hci]
  rcases exists_smul_normPt hc_ne with ⟨d, hd, hcd⟩
  have hfinal : pgVec r = ((w i / c i) * d) • pgVec (normPt c) := by
    calc pgVec r = w := rfl
      _ = (w i / c i) • c := hw_smul
      _ = (w i / c i) • (d • pgVec (normPt c)) := congrArg ((w i / c i) • ·) hcd
      _ = ((w i / c i) * d) • pgVec (normPt c) := by rw [smul_smul]
  exact eq_of_smul_pgVec (mul_ne_zero (div_ne_zero hwi hci) hd) hfinal

/-- The polar line `p^⊥` in `PG(2, K)`. -/
def polarLine {K : Type*} [Field K] [Fintype K] [DecidableEq K] (p : PG2 K) : Finset (PG2 K) :=
  Finset.univ.filter (fun r => dot3 (pgVec p) (pgVec r) = 0)

@[simp]
lemma mem_polarLine {K : Type*} [Field K] [Fintype K] [DecidableEq K] {p r : PG2 K} :
    r ∈ polarLine p ↔ dot3 (pgVec p) (pgVec r) = 0 := by
  simp [polarLine]

/-- Every polar line `p^⊥` in `PG(2, K)` has exact cardinality `|K| + 1`. -/
lemma card_polarLine {K : Type*} [Field K] [Fintype K] [DecidableEq K] (p : PG2 K) :
    (polarLine p).card = Fintype.card K + 1 := by
  suffices h : ∃ f : Option K → PG2 K,
      Function.Injective f ∧ ∀ r : PG2 K, r ∈ polarLine p ↔ ∃ t : Option K, f t = r by
    rcases h with ⟨f, hinj, hrange⟩
    have heq : polarLine p = Finset.univ.image f := by
      ext r; simp [hrange]
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option]
  rcases p with ⟨x, y⟩ | y | ⟨⟩
  · -- Case p = (1, x, y)
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · refine ⟨fun t => match t with | some a => Sum.inr (Sum.inl a) | none => Sum.inr (Sum.inr ()),
          ?_, ?_⟩
        · intro t₁ t₂ h; cases t₁ <;> cases t₂ <;> simp_all
        · intro r
          rcases r with ⟨a, b⟩ | a | ⟨⟩
          · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, hx, hy,
              one_mul, zero_mul, add_zero, one_ne_zero, false_iff]
            rintro ⟨t, ht⟩; cases t <;> cases ht
          · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
              pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2, hx, hy, mul_zero, zero_mul, add_zero,
              true_iff]
            exact ⟨some a, rfl⟩
          · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
              pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2, hx, hy, mul_zero, zero_mul, add_zero,
              true_iff]
            exact ⟨none, rfl⟩
      · refine ⟨fun t => match t with
          | some a => Sum.inl (a, -y⁻¹)
          | none => Sum.inr (Sum.inl 0), ?_, ?_⟩
        · intro t₁ t₂ h; cases t₁ <;> cases t₂ <;> simp_all
        · intro r
          rcases r with ⟨a, b⟩ | a | ⟨⟩
          · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, hx,
              zero_mul, add_zero, one_mul]
            constructor
            · intro h
              refine ⟨some a, ?_⟩
              have hb : b = -y⁻¹ := by
                have h1 : y * b = -1 := eq_neg_of_add_eq_zero_right h
                calc b = y⁻¹ * (y * b) := by rw [inv_mul_cancel_left₀ hy]
                  _ = y⁻¹ * (-1) := by rw [h1]
                  _ = -y⁻¹ := by ring
              simp [hb]
            · rintro ⟨t, ht⟩
              cases t with
              | none => cases ht
              | some a' =>
                simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
                rw [← ht.2]; field_simp [hy]; ring
          · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
              pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2, hx, zero_mul, mul_zero, zero_add]
            constructor
            · intro h
              have ha : a = 0 := (mul_eq_zero.mp h).resolve_left hy
              exact ⟨none, by simp [ha]⟩
            · rintro ⟨t, ht⟩
              cases t with
              | some _ => cases ht
              | none =>
                simp only [Sum.inr.injEq, Sum.inl.injEq] at ht
                rw [← ht, mul_zero]
          · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
              pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2, hx, mul_zero, add_zero,
              mul_one, zero_add, hy, false_iff]
            rintro ⟨t, ht⟩; cases t <;> cases ht
    · -- x ≠ 0
      refine ⟨fun t => match t with
        | some b => Sum.inl (-(1 + y * b) / x, b)
        | none => if y = 0 then Sum.inr (Sum.inr ()) else Sum.inr (Sum.inl (-x / y)), ?_, ?_⟩
      · intro t₁ t₂ h
        cases t₁ <;> cases t₂ <;> simp_all
        · split_ifs at h
        · split_ifs at h
      · intro r
        rcases r with ⟨a, b⟩ | a | ⟨⟩
        · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, one_mul]
          constructor
          · intro h
            refine ⟨some b, ?_⟩
            have ha : a = -(1 + y * b) / x := by
              field_simp [hx]; linear_combination h
            simp [ha]
          · rintro ⟨t, ht⟩
            cases t with
            | none => split_ifs at ht
            | some b' =>
              simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
              rw [← ht.1, ← ht.2]; field_simp [hx]; ring
        · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
            pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2, mul_zero, zero_add, mul_one]
          constructor
          · intro h
            have hy : y ≠ 0 := by
              intro hy0; rw [hy0, zero_mul, add_zero] at h; exact hx h
            have ha : a = -x / y := by
              field_simp [hy]; linear_combination h
            exact ⟨none, by simp [hy, ha]⟩
          · rintro ⟨t, ht⟩
            cases t with
            | some _ => cases ht
            | none =>
              split_ifs at ht with hy
              · cases ht
              · simp only [Sum.inr.injEq, Sum.inl.injEq] at ht
                rw [← ht]; field_simp [hy]; ring
        · simp only [mem_polarLine, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2,
            pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2, mul_zero, add_zero, zero_add, mul_one]
          constructor
          · intro hy; exact ⟨none, by simp [hy]⟩
          · rintro ⟨t, ht⟩
            cases t with
            | some _ => cases ht
            | none =>
              split_ifs at ht with hy
              · exact hy
              · cases ht
  · -- Case p = (0, 1, y)
    refine ⟨fun t => match t with
      | some z => Sum.inl (-y * z, z)
      | none => if y = 0 then Sum.inr (Sum.inr ()) else Sum.inr (Sum.inl (-y⁻¹)), ?_, ?_⟩
    · intro t₁ t₂ h
      cases t₁ <;> cases t₂ <;> simp_all
      · split_ifs at h
      · split_ifs at h
    · intro r
      rcases r with ⟨a, b⟩ | a | ⟨⟩
      · simp only [mem_polarLine, dot3, pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2,
          pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, zero_mul, zero_add, one_mul]
        constructor
        · intro h
          have ha : a = -y * b := by linear_combination h
          exact ⟨some b, by simp [ha]⟩
        · rintro ⟨t, ht⟩
          cases t with
          | none => split_ifs at ht
          | some z =>
            simp only [Sum.inl.injEq, Prod.mk.injEq] at ht
            rw [← ht.1, ← ht.2]; ring
      · simp only [mem_polarLine, dot3, pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2,
          mul_zero, zero_add, mul_one]
        constructor
        · intro h
          have hy : y ≠ 0 := by intro hy0; rw [hy0, zero_mul, add_zero] at h; exact one_ne_zero h
          have ha : a = -y⁻¹ := by
            field_simp [hy]; linear_combination h
          exact ⟨none, by simp [hy, ha]⟩
        · rintro ⟨t, ht⟩
          cases t with
          | some _ => cases ht
          | none =>
            split_ifs at ht with hy
            · cases ht
            · simp only [Sum.inr.injEq, Sum.inl.injEq] at ht
              rw [← ht]; field_simp [hy]; ring
      · simp only [mem_polarLine, dot3, pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2,
          pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2, mul_zero, add_zero, zero_add, mul_one]
        constructor
        · intro hy; exact ⟨none, by simp [hy]⟩
        · rintro ⟨t, ht⟩
          cases t with
          | some _ => cases ht
          | none =>
            split_ifs at ht with hy
            · exact hy
            · cases ht
  · -- Case p = (0, 0, 1)
    refine ⟨fun t => match t with
      | some a => Sum.inl (a, 0)
      | none => Sum.inr (Sum.inl 0), ?_, ?_⟩
    · intro t₁ t₂ h; cases t₁ <;> cases t₂ <;> simp_all
    · intro r
      rcases r with ⟨a, b⟩ | a | ⟨⟩
      · simp only [mem_polarLine, dot3, pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2,
          pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, zero_mul, zero_add, one_mul]
        constructor
        · intro hb; exact ⟨some a, by simp [hb]⟩
        · rintro ⟨t, ht⟩; cases t <;> simp_all
      · simp only [mem_polarLine, dot3, pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2,
          pgVec_inrl_0, pgVec_inrl_1, pgVec_inrl_2, zero_mul, zero_add, one_mul]
        constructor
        · intro ha; exact ⟨none, by simp [ha]⟩
        · rintro ⟨t, ht⟩; cases t <;> simp_all
      · simp only [mem_polarLine, dot3, pgVec_inrr_0, pgVec_inrr_1, pgVec_inrr_2,
          zero_mul, zero_add, one_mul, one_ne_zero, false_iff]
        rintro ⟨t, ht⟩; cases t <;> cases ht

/-! ### Exact count of isotropic points in `PG(2, K)` -/

/-- The set of isotropic (self-orthogonal) points in `PG(2, K)`. -/
def isotropicSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (PG2 K) :=
  Finset.univ.filter (fun p => dot3 (pgVec p) (pgVec p) = 0)

/-- In any finite field `K`, `1 + x² + y² = 0` has a solution by pigeonhole. -/
private lemma exists_sq_add_sq_add_one_eq_zero (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∃ x y : K, 1 + x * x + y * y = 0 := by
  let S₁ : Finset K := Finset.univ.image (fun x : K => x * x)
  let S₂ : Finset K := Finset.univ.image (fun y : K => -1 - y * y)
  have hS1_card : Fintype.card K + 1 ≤ 2 * S₁.card := by
    have h0 : (0 : K) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
    have hfib : ∀ z ∈ S₁.erase 0, (Finset.univ.filter (fun x : K => x * x = z)).card ≤ 2 := by
      intro z hz
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨a, _, ha⟩
      have hsub : Finset.univ.filter (fun x : K => x * x = z) ⊆ ({a, -a} : Finset K) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hdiff : (x - a) * (x + a) = 0 := by linear_combination hx - ha
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · simp [sub_eq_zero.mp h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    have hfib0 : (Finset.univ.filter (fun x : K => x * x = 0)).card = 1 := by
      have heq : Finset.univ.filter (fun x : K => x * x = 0) = {0} := by ext x; simp
      rw [heq, Finset.card_singleton]
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset K))
      (t := S₁) (f := fun x : K => x * x) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rw [Finset.card_univ, ← Finset.add_sum_erase _ _ h0, hfib0] at hpart
    have hle : ∑ z ∈ S₁.erase 0, (Finset.univ.filter (fun x : K => x * x = z)).card ≤
        2 * (S₁.erase 0).card := by
      calc ∑ z ∈ S₁.erase 0, (Finset.univ.filter (fun x : K => x * x = z)).card
          ≤ ∑ _z ∈ S₁.erase 0, 2 := Finset.sum_le_sum hfib
        _ = 2 * (S₁.erase 0).card := by simp [mul_comm]
    have her : (S₁.erase 0).card + 1 = S₁.card := Finset.card_erase_add_one h0
    omega
  have hS2_card : S₂.card = S₁.card := by
    have heq : S₂ = S₁.image (fun z => -1 - z) := by ext w; simp [S₁, S₂]
    rw [heq, Finset.card_image_of_injective]
    intro a b h; linear_combination -h
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hu : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle : (S₁ ∪ S₂).card ≤ Fintype.card K := Finset.card_le_univ _
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hz1, hz2⟩
  rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hz2 with ⟨y, _, hy⟩
  exact ⟨x, y, by linear_combination -hy⟩

/-- Every finite field `K` has exactly `|K| + 1` isotropic points in `PG(2, K)`. -/
lemma card_isotropicSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (isotropicSet K).card = Fintype.card K + 1 := by
  by_cases h2 : (2 : K) = 0
  · have heq : isotropicSet K = polarLine (Sum.inl (1, 1)) := by
      ext p
      simp only [isotropicSet, polarLine, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsq : ∀ a b c : K, a * a + b * b + c * c = (a + b + c) * (a + b + c) := by
        intro a b c
        have h2a : ∀ t : K, t + t = 0 := fun t => by
          have : (2 : K) * t = 0 := by rw [h2, zero_mul]
          linear_combination this
        linear_combination -(h2a (a * b)) - (h2a (a * c)) - (h2a (b * c))
      simp only [dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, one_mul]
      rw [hsq, mul_self_eq_zero]
    rw [heq, card_polarLine]
  · rcases exists_sq_add_sq_add_one_eq_zero K with ⟨x₀, y₀, hxy₀⟩
    let p₀ : PG2 K := Sum.inl (x₀, y₀)
    have hp₀_0 : pgVec p₀ 0 = 1 := rfl
    have hp₀_iso : dot3 (pgVec p₀) (pgVec p₀) = 0 := by
      simp only [p₀, dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, one_mul]
      exact hxy₀
    have hiso_orth_ne : ∀ r : PG2 K, r ∈ isotropicSet K → r ≠ p₀ →
        dot3 (pgVec p₀) (pgVec r) ≠ 0 := by
      intro r hr hrne horth
      simp only [isotropicSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have h1 : p₀ = normPt (cross3 (pgVec p₀) (pgVec r)) :=
        eq_normPt_cross3_of_dot3_zero hrne.symm hp₀_iso (by rw [dot3_comm]; exact horth)
      have h2 : r = normPt (cross3 (pgVec p₀) (pgVec r)) :=
        eq_normPt_cross3_of_dot3_zero hrne.symm horth hr
      exact hrne (h2.trans h1.symm)
    let L : Finset (PG2 K) := polarLine (Sum.inl (0, 0))
    have hL_coord0 : ∀ z : PG2 K, z ∈ L ↔ pgVec z 0 = 0 := by
      intro z
      simp [L, mem_polarLine, dot3]
    let z₀ : PG2 K := normPt (cross3 (pgVec p₀) (pgVec (Sum.inl (0, 0))))
    have hp₀_ne_e0 : p₀ ≠ Sum.inl (0, 0) := by
      intro h; rw [h] at hp₀_iso
      simp only [dot3, pgVec_inl_0, pgVec_inl_1, pgVec_inl_2, one_mul, mul_zero, add_zero] at hp₀_iso
      exact one_ne_zero hp₀_iso
    have hz₀_L : z₀ ∈ L := by
      rw [mem_polarLine]
      rcases exists_smul_normPt (cross3_pgVec_ne_zero hp₀_ne_e0) with ⟨c, hc, hcd⟩
      have hdot := dot3_cross3_right (pgVec p₀) (pgVec (Sum.inl (0, 0)))
      rw [hcd, dot3_smul_right] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hc
    have hz₀_orth : dot3 (pgVec p₀) (pgVec z₀) = 0 := by
      rcases exists_smul_normPt (cross3_pgVec_ne_zero hp₀_ne_e0) with ⟨c, hc, hcd⟩
      have hdot := dot3_cross3_left (pgVec p₀) (pgVec (Sum.inl (0, 0)))
      rw [hcd, dot3_smul_right] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hc
    have hz₀_unique : ∀ z ∈ L, dot3 (pgVec p₀) (pgVec z) = 0 → z = z₀ := by
      intro z hzL horth
      exact eq_normPt_cross3_of_dot3_zero hp₀_ne_e0 horth (mem_polarLine.mp hzL)
    let f : PG2 K → PG2 K := fun z =>
      if dot3 (pgVec p₀) (pgVec z) = 0 then p₀
      else normPt ((-dot3 (pgVec z) (pgVec z)) • pgVec p₀ + (2 * dot3 (pgVec p₀) (pgVec z)) • pgVec z)
    let g : PG2 K → PG2 K := fun r =>
      if r = p₀ then z₀
      else normPt (pgVec r + (-pgVec r 0) • pgVec p₀)
    have hf_mem : ∀ z ∈ L, f z ∈ isotropicSet K := by
      intro z _hzL
      simp only [f]
      split_ifs with horth
      · simp [isotropicSet, hp₀_iso]
      · let w := (-dot3 (pgVec z) (pgVec z)) • pgVec p₀ + (2 * dot3 (pgVec p₀) (pgVec z)) • pgVec z
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hdot : dot3 (pgVec p₀) w = 0 := by rw [hw0]; simp [dot3]
          simp only [w, dot3_add_right, dot3_smul_right, hp₀_iso, mul_zero, zero_add] at hdot
          exact mul_ne_zero (mul_ne_zero h2 horth) horth (by linear_combination hdot)
        rcases exists_smul_normPt hw_ne with ⟨c, hc, hcw⟩
        have hww : dot3 w w = 0 := by
          have hcomm := dot3_comm (pgVec z) (pgVec p₀)
          simp only [w, dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right, hp₀_iso,
            hcomm]
          ring
        rw [hcw, dot3_smul_left, dot3_smul_right] at hww
        have hnn : dot3 (pgVec (normPt w)) (pgVec (normPt w)) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hww).resolve_left hc)).resolve_left hc
        simp only [isotropicSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnn
    have hgf : ∀ z ∈ L, g (f z) = z := by
      intro z hzL
      have hz0 : pgVec z 0 = 0 := (hL_coord0 z).mp hzL
      simp only [f]
      split_ifs with horth
      · simp only [g, ite_true]
        exact (hz₀_unique z hzL horth).symm
      · let w := (-dot3 (pgVec z) (pgVec z)) • pgVec p₀ + (2 * dot3 (pgVec p₀) (pgVec z)) • pgVec z
        change g (normPt w) = z
        have hw_dot : dot3 (pgVec p₀) w ≠ 0 := by
          simp only [w, dot3_add_right, dot3_smul_right, hp₀_iso, mul_zero, zero_add]
          intro h0
          exact mul_ne_zero (mul_ne_zero h2 horth) horth (by linear_combination h0)
        have hw_ne : w ≠ 0 := fun h0 => hw_dot (by rw [h0]; simp [dot3])
        rcases exists_smul_normPt hw_ne with ⟨c, hc, hcw⟩
        have hnw_ne : normPt w ≠ p₀ := by
          intro h; rw [h] at hcw
          apply hw_dot; rw [hcw, dot3_smul_right, hp₀_iso, mul_zero]
        simp only [g, hnw_ne, ite_false]
        let u := pgVec (normPt w) + (-pgVec (normPt w) 0) • pgVec p₀
        have hu_eq : c • u = (2 * dot3 (pgVec p₀) (pgVec z)) • pgVec z := by
          ext i
          have hci := congrFun hcw i
          have hc0 := congrFun hcw 0
          simp only [w, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₀_0,
            hz0, mul_zero, add_zero, mul_one] at hci hc0 ⊢
          linear_combination -hci + hc0 * pgVec p₀ i
        have hu_ne : u ≠ 0 := by
          intro hu0
          rw [hu0, smul_zero] at hu_eq
          have h2d : 2 * dot3 (pgVec p₀) (pgVec z) ≠ 0 := mul_ne_zero h2 horth
          apply pgVec_ne_zero z
          ext i
          have hi := congrFun hu_eq i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi.symm).resolve_left h2d
        rcases exists_smul_normPt hu_ne with ⟨d, hd, hdu⟩
        have hz_eq : pgVec z = ((c * d) / (2 * dot3 (pgVec p₀) (pgVec z))) • pgVec (normPt u) := by
          have h2d : 2 * dot3 (pgVec p₀) (pgVec z) ≠ 0 := mul_ne_zero h2 horth
          ext i
          have hi := congrFun hu_eq i
          have hdi := congrFun hdu i
          simp only [Pi.smul_apply, smul_eq_mul] at hi hdi ⊢
          rw [hdi] at hi
          field_simp [h2d]; linear_combination -hi
        exact (eq_of_smul_pgVec (div_ne_zero (mul_ne_zero hc hd) (mul_ne_zero h2 horth)) hz_eq).symm
    have hfg : ∀ r ∈ isotropicSet K, g r ∈ L ∧ f (g r) = r := by
      intro r hr
      by_cases hrp : r = p₀
      · subst hrp
        simp [g, f, hz₀_orth, hz₀_L]
      · have hr_iso : dot3 (pgVec r) (pgVec r) = 0 := by
          simp only [isotropicSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr; exact hr
        have horth_ne : dot3 (pgVec p₀) (pgVec r) ≠ 0 := hiso_orth_ne r hr hrp
        let u := pgVec r + (-pgVec r 0) • pgVec p₀
        have hu_ne : u ≠ 0 := by
          intro hu0
          have hsm : pgVec r = (pgVec r 0) • pgVec p₀ := by
            ext i; have hi := congrFun hu0 i
            simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            linear_combination hi
          have hr0_ne : pgVec r 0 ≠ 0 := by
            intro hr0; rw [hr0, zero_smul] at hsm; exact pgVec_ne_zero r hsm
          exact hrp (eq_of_smul_pgVec hr0_ne hsm)
        rcases exists_smul_normPt hu_ne with ⟨d, hd, hdu⟩
        have hgr_eq : g r = normPt u := by simp [g, hrp, u]
        have hgr_L : g r ∈ L := by
          rw [hgr_eq, hL_coord0]
          have h0 := congrFun hdu 0
          simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₀_0,
            mul_one, add_neg_cancel] at h0
          exact (mul_eq_zero.mp h0.symm).resolve_left hd
        refine ⟨hgr_L, ?_⟩
        rw [hgr_eq]
        have hdot_p0_u : dot3 (pgVec p₀) u = dot3 (pgVec p₀) (pgVec r) := by
          simp only [u, dot3_add_right, dot3_smul_right, hp₀_iso, mul_zero, add_zero]
        have hdot_u_u : dot3 u u = -2 * pgVec r 0 * dot3 (pgVec p₀) (pgVec r) := by
          have hcomm := dot3_comm (pgVec r) (pgVec p₀)
          simp only [u, dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right,
            hr_iso, hp₀_iso, hcomm]
          ring
        have hdot_p0_z : dot3 (pgVec p₀) (pgVec (normPt u)) = dot3 (pgVec p₀) (pgVec r) / d := by
          have := congrArg (dot3 (pgVec p₀)) hdu
          rw [hdot_p0_u, dot3_smul_right] at this
          field_simp [hd]; linear_combination -this
        have hdot_z_z : dot3 (pgVec (normPt u)) (pgVec (normPt u)) =
            (-2 * pgVec r 0 * dot3 (pgVec p₀) (pgVec r)) / (d * d) := by
          have := congrArg (fun v => dot3 v v) hdu
          rw [hdot_u_u, dot3_smul_left, dot3_smul_right] at this
          field_simp [hd]; linear_combination -this
        have hz_orth_ne : dot3 (pgVec p₀) (pgVec (normPt u)) ≠ 0 := by
          rw [hdot_p0_z]; exact div_ne_zero horth_ne hd
        simp only [f, hz_orth_ne, ite_false]
        let w := (-dot3 (pgVec (normPt u)) (pgVec (normPt u))) • pgVec p₀ +
                 (2 * dot3 (pgVec p₀) (pgVec (normPt u))) • pgVec (normPt u)
        change normPt w = r
        have hw_eq : w = (2 * dot3 (pgVec p₀) (pgVec r) / (d * d)) • pgVec r := by
          ext i
          have hdi := congrFun hdu i
          simp only [w, hdot_p0_z, hdot_z_z, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdi ⊢
          have hnorm_i : pgVec (normPt u) i = (pgVec r i + -pgVec r 0 * pgVec p₀ i) / d := by
            field_simp [hd]; linear_combination -hdi
          rw [hnorm_i]
          field_simp [hd]; ring
        have hw_ne : w ≠ 0 := by
          rw [hw_eq]
          intro h0
          have hc_ne : 2 * dot3 (pgVec p₀) (pgVec r) / (d * d) ≠ 0 :=
            div_ne_zero (mul_ne_zero h2 horth_ne) (mul_ne_zero hd hd)
          apply pgVec_ne_zero r
          ext i; have hi := congrFun h0 i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left hc_ne
        rcases exists_smul_normPt hw_ne with ⟨c, hc, hcw⟩
        have hfinal : pgVec r = (c * (d * d) / (2 * dot3 (pgVec p₀) (pgVec r))) • pgVec (normPt w) := by
          have h2d : 2 * dot3 (pgVec p₀) (pgVec r) ≠ 0 := mul_ne_zero h2 horth_ne
          ext i
          have h1 := congrFun hw_eq i
          have h2i := congrFun hcw i
          simp only [Pi.smul_apply, smul_eq_mul] at h1 h2i ⊢
          rw [h1] at h2i
          field_simp [h2d, hd] at h2i ⊢
          linear_combination h2i
        exact (eq_of_smul_pgVec (div_ne_zero (mul_ne_zero hc (mul_ne_zero hd hd))
          (mul_ne_zero h2 horth_ne)) hfinal).symm
    have himg : isotropicSet K = L.image f := by
      ext r
      simp only [Finset.mem_image]
      constructor
      · intro hr; exact ⟨g r, (hfg r hr).1, (hfg r hr).2⟩
      · rintro ⟨z, hzL, rfl⟩; exact hf_mem z hzL
    have hinj : Set.InjOn f (L : Set (PG2 K)) := by
      intro z₁ hz₁ z₂ hz₂ hfeq
      have h1 := hgf z₁ hz₁
      have h2 := hgf z₂ hz₂
      rw [hfeq] at h1
      exact h1.symm.trans h2
    rw [himg, Finset.card_image_of_injOn hinj]
    exact card_polarLine (Sum.inl (0, 0))

/-! ### Erdős–Rényi Polarity Graph `G_K` and Nash Equilibrium Proof -/

/-- The Erdős–Rényi polarity graph on `PG(2, K)`: distinct points `p, r` are adjacent iff
`p · r = 0`. -/
def polarityGraph (K : Type*) [Field K] : SimpleGraph (PG2 K) where
  Adj p r := p ≠ r ∧ dot3 (pgVec p) (pgVec r) = 0
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rw [dot3_comm]; exact h⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

lemma polarityGraph_hasDiamLeTwo (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    HasDiamLeTwo (polarityGraph K) := by
  intro u
  ext v
  simp only [mem_twoNeighborhood, Finset.mem_univ, iff_true]
  by_cases hvu : v = u
  · exact Or.inl hvu
  · by_cases horth : dot3 (pgVec u) (pgVec v) = 0
    · exact Or.inr (Or.inl ⟨Ne.symm hvu, horth⟩)
    · let w := normPt (cross3 (pgVec u) (pgVec v))
      rcases exists_smul_normPt (cross3_pgVec_ne_zero (Ne.symm hvu)) with ⟨c, hc, hcw⟩
      have hdu : dot3 (pgVec u) (pgVec w) = 0 := by
        have h := dot3_cross3_left (pgVec u) (pgVec v)
        rw [hcw, dot3_smul_right] at h
        exact (mul_eq_zero.mp h).resolve_left hc
      have hdv : dot3 (pgVec v) (pgVec w) = 0 := by
        have h := dot3_cross3_right (pgVec u) (pgVec v)
        rw [hcw, dot3_smul_right] at h
        exact (mul_eq_zero.mp h).resolve_left hc
      have huw : u ≠ w := by
        intro h; rw [← h, dot3_comm] at hdv; exact horth hdv
      have hvw : w ≠ v := by
        intro h; rw [h] at hdu; exact horth hdu
      exact Or.inr (Or.inr ⟨w, ⟨huw, hdu⟩, ⟨hvw, by rw [dot3_comm]; exact hdv⟩⟩)

lemma polarityGraph_openNbr_eq (K : Type*) [Field K] [Fintype K] [DecidableEq K] (u : PG2 K) :
    openNbr (polarityGraph K) u = (polarLine u).erase u := by
  ext v
  simp only [mem_openNbr, polarityGraph, Finset.mem_erase, mem_polarLine]
  constructor
  · rintro ⟨hne, hdot⟩; exact ⟨hne.symm, hdot⟩
  · rintro ⟨hne, hdot⟩; exact ⟨hne.symm, hdot⟩

lemma polarityGraph_deg (K : Type*) [Field K] [Fintype K] [DecidableEq K] (u : PG2 K) :
    (openNbr (polarityGraph K) u).card =
      if u ∈ isotropicSet K then Fintype.card K else Fintype.card K + 1 := by
  rw [polarityGraph_openNbr_eq]
  by_cases hiso : u ∈ isotropicSet K
  · simp only [hiso, ite_true]
    have hmem : u ∈ polarLine u := by
      simp only [isotropicSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiso
      exact mem_polarLine.mpr hiso
    have h1 := Finset.card_erase_add_one hmem
    have h2 := card_polarLine u
    omega
  · simp only [hiso, ite_false]
    have hnot : u ∉ polarLine u := by
      intro hmem
      apply hiso
      simp only [isotropicSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_polarLine.mp hmem
    rw [Finset.erase_eq_of_notMem hnot, card_polarLine]

lemma polarityGraph_sum_deg (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∑ u : PG2 K, (openNbr (polarityGraph K) u).card =
      Fintype.card K * (Fintype.card K + 1) ^ 2 := by
  let q := Fintype.card K
  have h1 : ∑ u : PG2 K, (openNbr (polarityGraph K) u).card =
      ∑ u : PG2 K, (if u ∈ isotropicSet K then q else q + 1) := by
    refine Finset.sum_congr rfl fun u _ => polarityGraph_deg K u
  rw [h1]
  have hsplit : ∑ u : PG2 K, (if u ∈ isotropicSet K then q else q + 1) =
      (isotropicSet K).card * q + (Finset.univ \ isotropicSet K).card * (q + 1) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (PG2 K)))
      (p := fun u => u ∈ isotropicSet K)
      (f := fun u => if u ∈ isotropicSet K then q else q + 1)).symm
    rw [hpart]
    have hA : ∑ u ∈ Finset.univ.filter (fun u => u ∈ isotropicSet K),
        (if u ∈ isotropicSet K then q else q + 1) = (isotropicSet K).card * q := by
      have hf : Finset.univ.filter (fun u => u ∈ isotropicSet K) = isotropicSet K := by
        ext u; simp
      rw [hf]
      calc ∑ u ∈ isotropicSet K, (if u ∈ isotropicSet K then q else q + 1)
          = ∑ _u ∈ isotropicSet K, q := Finset.sum_congr rfl fun u hu => by simp [hu]
        _ = (isotropicSet K).card * q := by simp
    have hB : ∑ u ∈ Finset.univ.filter (fun u => u ∉ isotropicSet K),
        (if u ∈ isotropicSet K then q else q + 1) = (Finset.univ \ isotropicSet K).card * (q + 1) := by
      have hf : Finset.univ.filter (fun u => u ∉ isotropicSet K) = Finset.univ \ isotropicSet K := by
        ext u; simp
      rw [hf]
      calc ∑ u ∈ Finset.univ \ isotropicSet K, (if u ∈ isotropicSet K then q else q + 1)
          = ∑ _u ∈ Finset.univ \ isotropicSet K, (q + 1) :=
              Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_sdiff.mp hu).2]
        _ = (Finset.univ \ isotropicSet K).card * (q + 1) := by simp
    rw [hA, hB]
  rw [hsplit]
  have hiso := card_isotropicSet K
  have htot := card_sdiff_univ (isotropicSet K)
  have hPG := card_PG2 K
  have hcomp : (Finset.univ \ isotropicSet K).card = q ^ 2 := by
    change (Finset.univ \ isotropicSet K).card = (Fintype.card K) ^ 2
    omega
  rw [hiso, hcomp]
  change (q + 1) * q + q ^ 2 * (q + 1) = q * (q + 1) ^ 2
  ring

/-- Core deviation lower bound for any orientation `s` of `polarityGraph K`:
if agent `u` buys `k = |s u|` edges and deviates to any `S'` with `u ∉ S'`,
let `m = |s u \ S'|`, `b = |S' \ s u|`.
Then `u` misses at least `m * (q - 1) - b * (m + 1)` vertices. -/
private lemma polarity_deviation_uncovered_bound
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {s : StrategyProfile (PG2 K)} (hO : IsOrientation (polarityGraph K) s)
    (u : PG2 K) (S' : Finset (PG2 K)) (_huS' : u ∉ S') :
    (s u \ S').card * (Fintype.card K - 1) ≤
      (Finset.univ \ twoNeighborhood (createdGraph (Function.update s u S')) u).card +
      (S' \ s u).card * ((s u \ S').card + 1) := by
  classical
  let q := Fintype.card K
  let m := (s u \ S').card
  let b := (S' \ s u).card
  let G := polarityGraph K
  let s' := Function.update s u S'
  let G' := createdGraph s'
  let M : Finset (PG2 K) := s u \ S'
  let B : Finset (PG2 K) := S' \ s u
  let piece : PG2 K → Finset (PG2 K) := fun w =>
    (polarLine w).filter (fun x => x ≠ u ∧ x ∉ polarLine u)
  let W : Finset (PG2 K) := M.biUnion piece
  have hM_adj : ∀ w ∈ M, G.Adj u w := by
    intro w hw
    have hw_su : w ∈ s u := (Finset.mem_sdiff.mp hw).1
    dsimp only [G]
    rw [← hO.2.1]
    exact createdGraph_adj_of_mem hO.1 hw_su
  have hpiece_card : ∀ w ∈ M, q - 1 ≤ (piece w).card := by
    intro w hw
    have hadj := hM_adj w hw
    have hwu : w ≠ u := hadj.1.symm
    let p_int := normPt (cross3 (pgVec u) (pgVec w))
    have hsub : (polarLine w \ ({u, p_int} : Finset (PG2 K))) ⊆ piece w := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      simp only [piece, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
      refine ⟨hx.1, hx.2.1, ?_⟩
      intro hxu
      have hx_eq : x = p_int :=
        eq_normPt_cross3_of_dot3_zero hwu.symm (mem_polarLine.mp hxu) (mem_polarLine.mp hx.1)
      exact hx.2.2 hx_eq
    have h1 := Finset.card_le_card hsub
    have h2 : (polarLine w).card - ({u, p_int} : Finset (PG2 K)).card ≤
        (polarLine w \ ({u, p_int} : Finset (PG2 K))).card :=
      Finset.le_card_sdiff _ _
    have h3 : ({u, p_int} : Finset (PG2 K)).card ≤ 2 := Finset.card_le_two
    have h4 := card_polarLine w
    omega
  have hdisj : Set.PairwiseDisjoint (M : Set (PG2 K)) piece := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (piece w₁) (piece w₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [piece, Finset.mem_filter, mem_polarLine] at hx₁ hx₂
    have h1 := hM_adj w₁ hw₁
    have h2 := hM_adj w₂ hw₂
    have hx_eq : x = normPt (cross3 (pgVec w₁) (pgVec w₂)) :=
      eq_normPt_cross3_of_dot3_zero hne hx₁.1 hx₂.1
    have hu_eq : u = normPt (cross3 (pgVec w₁) (pgVec w₂)) :=
      eq_normPt_cross3_of_dot3_zero hne (by rw [dot3_comm]; exact h1.2) (by rw [dot3_comm]; exact h2.2)
    exact hx₁.2.1 (hx_eq.trans hu_eq.symm)
  have hW_card : m * (q - 1) ≤ W.card := by
    rw [Finset.card_biUnion hdisj]
    calc m * (q - 1) = ∑ _w ∈ M, (q - 1) := by simp [m, M]
      _ ≤ ∑ w ∈ M, (piece w).card := Finset.sum_le_sum hpiece_card
  have hcov : W ∩ twoNeighborhood G' u ⊆ B.biUnion (fun v => W ∩ closedNbr G v) := by
    intro x hx
    rw [Finset.mem_inter, mem_twoNeighborhood] at hx
    rcases hx with ⟨hxW, hxN2⟩
    rcases Finset.mem_biUnion.mp hxW with ⟨w, hwM, hx_piece⟩
    simp only [piece, Finset.mem_filter, mem_polarLine] at hx_piece
    rcases hx_piece with ⟨hxw_dot, hxu, hx_not_u⟩
    have hx_not_Gadj_u : ¬ G.Adj u x := fun h => hx_not_u h.2
    have hG'ux_imp : ∀ y : PG2 K, G'.Adj u y → y ∈ inNbr s u ∨ y ∈ S' := by
      rintro y ⟨huy, h1 | h2⟩
      · right; dsimp only [s'] at h1; rwa [Function.update_self] at h1
      · left
        rw [mem_inNbr]
        dsimp only [s'] at h2; rwa [Function.update_of_ne huy.symm] at h2
    rcases hxN2 with hxu' | hG'ux | ⟨v, hG'uv, hG'vx⟩
    · exact absurd hxu' hxu
    · have hx_in_B : x ∈ B := by
        rcases hG'ux_imp x hG'ux with hxin | hxS'
        · exfalso
          apply hx_not_Gadj_u
          dsimp only [G]; rw [← hO.2.1]
          exact (createdGraph_adj_of_mem hO.1 (mem_inNbr.mp hxin)).symm
        · refine Finset.mem_sdiff.mpr ⟨hxS', ?_⟩
          intro hxsu
          apply hx_not_Gadj_u
          dsimp only [G]; rw [← hO.2.1]
          exact createdGraph_adj_of_mem hO.1 hxsu
      exact Finset.mem_biUnion.mpr ⟨x, hx_in_B, Finset.mem_inter.mpr ⟨hxW, self_mem_closedNbr G x⟩⟩
    · have hvu : v ≠ u := hG'uv.1.symm
      have hGvx : G.Adj v x := by
        dsimp only [G]; rw [← hO.2.1]
        exact (createdGraph_update_adj_of_ne s u S' hvu hxu).mp hG'vx
      have hv_in_B : v ∈ B := by
        rcases hG'ux_imp v hG'uv with hvin | hvS'
        · exfalso
          have hv_adj_u : G.Adj u v := by
            dsimp only [G]; rw [← hO.2.1]
            exact (createdGraph_adj_of_mem hO.1 (mem_inNbr.mp hvin)).symm
          have hvw : v ≠ w := by
            rintro rfl
            exact hO.2.2 u v (Finset.mem_sdiff.mp hwM).1 (mem_inNbr.mp hvin)
          have h1 := hM_adj w hwM
          have hx_eq : x = normPt (cross3 (pgVec v) (pgVec w)) :=
            eq_normPt_cross3_of_dot3_zero hvw hGvx.2 hxw_dot
          have hu_eq : u = normPt (cross3 (pgVec v) (pgVec w)) :=
            eq_normPt_cross3_of_dot3_zero hvw (by rw [dot3_comm]; exact hv_adj_u.2)
              (by rw [dot3_comm]; exact h1.2)
          exact hxu (hx_eq.trans hu_eq.symm)
        · refine Finset.mem_sdiff.mpr ⟨hvS', ?_⟩
          intro hvsu
          have hvw : v ≠ w := by
            rintro rfl; exact (Finset.mem_sdiff.mp hwM).2 hvS'
          have hv_adj_u : G.Adj u v := by
            dsimp only [G]; rw [← hO.2.1]
            exact createdGraph_adj_of_mem hO.1 hvsu
          have h1 := hM_adj w hwM
          have hx_eq : x = normPt (cross3 (pgVec v) (pgVec w)) :=
            eq_normPt_cross3_of_dot3_zero hvw hGvx.2 hxw_dot
          have hu_eq : u = normPt (cross3 (pgVec v) (pgVec w)) :=
            eq_normPt_cross3_of_dot3_zero hvw (by rw [dot3_comm]; exact hv_adj_u.2)
              (by rw [dot3_comm]; exact h1.2)
          exact hxu (hx_eq.trans hu_eq.symm)
      exact Finset.mem_biUnion.mpr
        ⟨v, hv_in_B, Finset.mem_inter.mpr ⟨hxW, mem_closedNbr.mpr (Or.inr hGvx)⟩⟩
  have hv_bound : ∀ v ∈ B, (W ∩ closedNbr G v).card ≤ m + 1 := by
    intro v hvB
    by_cases hv_u : v ∈ polarLine u
    · have hempty : W ∩ closedNbr G v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, mem_closedNbr] at hx
        rcases Finset.mem_biUnion.mp hx.1 with ⟨w, hwM, hx_p⟩
        simp only [piece, Finset.mem_filter, mem_polarLine] at hx_p
        rcases hx.2 with rfl | hGvx
        · exact hx_p.2.2 (mem_polarLine.mp hv_u)
        · have hvw : v ≠ w := by
            rintro rfl
            exact (Finset.mem_sdiff.mp hvB).2 (Finset.mem_sdiff.mp hwM).1
          have h1 := hM_adj w hwM
          have hx_eq : x = normPt (cross3 (pgVec v) (pgVec w)) :=
            eq_normPt_cross3_of_dot3_zero hvw hGvx.2 hx_p.1
          have hu_eq : u = normPt (cross3 (pgVec v) (pgVec w)) :=
            eq_normPt_cross3_of_dot3_zero hvw (by rw [dot3_comm]; exact mem_polarLine.mp hv_u)
              (by rw [dot3_comm]; exact h1.2)
          exact hx_p.2.1 (hx_eq.trans hu_eq.symm)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hsub : W ∩ closedNbr G v ⊆ insert v (M.image (fun w => normPt (cross3 (pgVec v) (pgVec w)))) := by
        intro x hx
        rw [Finset.mem_inter, mem_closedNbr] at hx
        rw [Finset.mem_insert, Finset.mem_image]
        rcases hx.2 with rfl | hGvx
        · exact Or.inl rfl
        · right
          rcases Finset.mem_biUnion.mp hx.1 with ⟨w, hwM, hx_p⟩
          simp only [piece, Finset.mem_filter, mem_polarLine] at hx_p
          have hvw : v ≠ w := by
            rintro rfl
            exact hv_u (mem_polarLine.mpr (hM_adj v hwM).2)
          exact ⟨w, hwM, (eq_normPt_cross3_of_dot3_zero hvw hGvx.2 hx_p.1).symm⟩
      calc (W ∩ closedNbr G v).card
          ≤ (insert v (M.image (fun w => normPt (cross3 (pgVec v) (pgVec w))))).card :=
              Finset.card_le_card hsub
        _ ≤ (M.image (fun w => normPt (cross3 (pgVec v) (pgVec w)))).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ M.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  have hcov_card : (W ∩ twoNeighborhood G' u).card ≤ b * (m + 1) := by
    calc (W ∩ twoNeighborhood G' u).card
        ≤ (B.biUnion (fun v => W ∩ closedNbr G v)).card := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ B, (W ∩ closedNbr G v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ B, (m + 1) := Finset.sum_le_sum hv_bound
      _ = b * (m + 1) := by simp [b, B]
  have hW_split : (W \ twoNeighborhood G' u).card + (W ∩ twoNeighborhood G' u).card = W.card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hmiss_ge : (W \ twoNeighborhood G' u).card ≤ (Finset.univ \ twoNeighborhood G' u).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ W) (Finset.Subset.refl _))
  change m * (q - 1) ≤ (Finset.univ \ twoNeighborhood G' u).card + b * (m + 1)
  omega

/-- Algebraic core: if `q ≥ 5` and `0 < α ≤ q - 1`, any balanced orientation of
`polarityGraph K` is a Pure NE. -/
private lemma polarity_balanced_isPureNE
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : 5 ≤ Fintype.card K)
    {s : StrategyProfile (PG2 K)} (hO : IsOrientation (polarityGraph K) s)
    (hBal : ∀ u : PG2 K, 2 * (s u).card ≤ (openNbr (polarityGraph K) u).card + 1)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ (Fintype.card K : ℝ) - 1) :
    IsPureNE α s := by
  let q := Fintype.card K
  have hα' : α ≤ (q : ℝ) - 1 := hα
  have hDiam : HasDiamLeTwo (createdGraph s) := by
    rw [hO.2.1]; exact polarityGraph_hasDiamLeTwo K
  refine ⟨hO.1, fun u S' huS' => ?_⟩
  have hk_le : (s u).card ≤ q - 2 := by
    have hdeg := polarityGraph_deg K u
    have hle1 : (openNbr (polarityGraph K) u).card ≤ q + 1 := by
      rw [hdeg]; split_ifs <;> omega
    have hb := hBal u
    omega
  let a : ℕ := (s u ∩ S').card
  let m : ℕ := (s u \ S').card
  let b : ℕ := (S' \ s u).card
  have hsu_split : m + a = (s u).card := Finset.card_sdiff_add_card_inter (s u) S'
  have hS'_split : b + a = S'.card := by
    have h := Finset.card_sdiff_add_card_inter S' (s u)
    rwa [Finset.inter_comm] at h
  have hmiss_nat := polarity_deviation_uncovered_bound K hO u S' huS'
  have hu_curr : agentCost α s u = α * ((s u).card : ℝ) := by
    unfold agentCost
    rw [hDiam u]; simp
  rw [hu_curr]
  unfold agentCost
  simp only [Function.update_self]
  let miss : ℕ := (Finset.univ \ twoNeighborhood (createdGraph (Function.update s u S')) u).card
  change α * ((s u).card : ℝ) ≤ α * (S'.card : ℝ) + (miss : ℝ)
  have hm_le : m ≤ q - 2 := by omega
  have hsu_r : ((s u).card : ℝ) = (m : ℝ) + (a : ℝ) := by exact_mod_cast hsu_split.symm
  have hS'_r : (S'.card : ℝ) = (b : ℝ) + (a : ℝ) := by exact_mod_cast hS'_split.symm
  rw [hsu_r, hS'_r]
  by_cases hm0 : m = 0
  · rw [hm0]
    have hmiss_nn : (0 : ℝ) ≤ (miss : ℝ) := Nat.cast_nonneg _
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_add]
    nlinarith
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hmiss_r : (m : ℝ) * ((q : ℝ) - 1) ≤ (miss : ℝ) + (b : ℝ) * ((m : ℝ) + 1) := by
      have hq1 : 1 ≤ q := by omega
      have hcast : ((m * (q - 1) : ℕ) : ℝ) ≤ ((miss + b * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hmiss_nat
      rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, Nat.cast_add, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have hm_le_r : (m : ℝ) ≤ (q : ℝ) - 2 := by
      have hq2 : 2 ≤ q := by omega
      have hcast : (m : ℝ) ≤ ((q - 2 : ℕ) : ℝ) := by exact_mod_cast hm_le
      rwa [Nat.cast_sub hq2, Nat.cast_ofNat] at hcast
    have hm_pos_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    have hmiss_nn : (0 : ℝ) ≤ (miss : ℝ) := Nat.cast_nonneg _
    by_cases hcase : (m : ℝ) * ((q : ℝ) - 1) ≤ (b : ℝ) * ((m : ℝ) + 1)
    · have hbm : (m : ℝ) ≤ (b : ℝ) := by nlinarith
      nlinarith
    · push Not at hcase
      by_cases hsign : (m : ℝ) + 1 - α ≤ 0
      · nlinarith
      · push Not at hsign
        have hstep1 : ((b : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) + 1 - α) ≤
            ((m : ℝ) * ((q : ℝ) - 1)) * ((m : ℝ) + 1 - α) := by nlinarith
        have hstep2 : 0 ≤ (m : ℝ) * α * ((q : ℝ) - 2 - (m : ℝ)) := mul_nonneg (mul_nonneg (by linarith) hα0.le) (by linarith)
        have hkey : 0 ≤ ((b : ℝ) * α + (miss : ℝ) - (m : ℝ) * α) * ((m : ℝ) + 1) := by
          have hlower : (m : ℝ) * ((q : ℝ) - 1 - α) - (b : ℝ) * ((m : ℝ) + 1 - α) ≤
              (b : ℝ) * α + (miss : ℝ) - (m : ℝ) * α := by linarith
          have hmul : ((m : ℝ) * ((q : ℝ) - 1 - α) - (b : ℝ) * ((m : ℝ) + 1 - α)) * ((m : ℝ) + 1) ≤
              ((b : ℝ) * α + (miss : ℝ) - (m : ℝ) * α) * ((m : ℝ) + 1) := by nlinarith
          have hid : ((m : ℝ) * ((q : ℝ) - 1 - α) - (b : ℝ) * ((m : ℝ) + 1 - α)) * ((m : ℝ) + 1) =
              (m : ℝ) * α * ((q : ℝ) - 2 - (m : ℝ)) +
              (((m : ℝ) * ((q : ℝ) - 1)) * ((m : ℝ) + 1 - α) -
               ((b : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) + 1 - α)) := by ring
          linarith
        nlinarith

/-- Strict Pure NE version for `q ≥ 7` and `0 < α < q - 1`. -/
private lemma polarity_balanced_isStrictPureNE
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : 7 ≤ Fintype.card K)
    {s : StrategyProfile (PG2 K)} (hO : IsOrientation (polarityGraph K) s)
    (hBal : ∀ u : PG2 K, 2 * (s u).card ≤ (openNbr (polarityGraph K) u).card + 1)
    {α : ℝ} (hα0 : 0 < α) (hα : α < (Fintype.card K : ℝ) - 1) :
    IsStrictPureNE α s := by
  let q := Fintype.card K
  have hα' : α < (q : ℝ) - 1 := hα
  have hDiam : HasDiamLeTwo (createdGraph s) := by
    rw [hO.2.1]; exact polarityGraph_hasDiamLeTwo K
  refine ⟨hO.1, fun u S' huS' hne => ?_⟩
  have hk_le : (s u).card ≤ q - 3 := by
    have hdeg := polarityGraph_deg K u
    have hle1 : (openNbr (polarityGraph K) u).card ≤ q + 1 := by
      rw [hdeg]; split_ifs <;> omega
    have hb := hBal u
    omega
  let a : ℕ := (s u ∩ S').card
  let m : ℕ := (s u \ S').card
  let b : ℕ := (S' \ s u).card
  have hsu_split : m + a = (s u).card := Finset.card_sdiff_add_card_inter (s u) S'
  have hS'_split : b + a = S'.card := by
    have h := Finset.card_sdiff_add_card_inter S' (s u)
    rwa [Finset.inter_comm] at h
  have hmiss_nat := polarity_deviation_uncovered_bound K hO u S' huS'
  have hu_curr : agentCost α s u = α * ((s u).card : ℝ) := by
    unfold agentCost
    rw [hDiam u]; simp
  rw [hu_curr]
  unfold agentCost
  simp only [Function.update_self]
  let miss : ℕ := (Finset.univ \ twoNeighborhood (createdGraph (Function.update s u S')) u).card
  change α * ((s u).card : ℝ) < α * (S'.card : ℝ) + (miss : ℝ)
  have hm_le : m ≤ q - 3 := by omega
  have hsu_r : ((s u).card : ℝ) = (m : ℝ) + (a : ℝ) := by exact_mod_cast hsu_split.symm
  have hS'_r : (S'.card : ℝ) = (b : ℝ) + (a : ℝ) := by exact_mod_cast hS'_split.symm
  rw [hsu_r, hS'_r]
  by_cases hm0 : m = 0
  · have hsub : s u ⊆ S' := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm0)
    have hb_pos : 1 ≤ b := by
      apply Finset.card_pos.mpr
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.Subset.antisymm hempty hsub)
    have hb_r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
    have hmiss_nn : (0 : ℝ) ≤ (miss : ℝ) := Nat.cast_nonneg _
    rw [hm0]
    simp only [Nat.cast_zero, zero_add]
    nlinarith
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hmiss_r : (m : ℝ) * ((q : ℝ) - 1) ≤ (miss : ℝ) + (b : ℝ) * ((m : ℝ) + 1) := by
      have hq1 : 1 ≤ q := by omega
      have hcast : ((m * (q - 1) : ℕ) : ℝ) ≤ ((miss + b * (m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hmiss_nat
      rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one, Nat.cast_add, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    have hm_le_r : (m : ℝ) ≤ (q : ℝ) - 3 := by
      have hq3 : 3 ≤ q := by omega
      have hcast : (m : ℝ) ≤ ((q - 3 : ℕ) : ℝ) := by exact_mod_cast hm_le
      rwa [Nat.cast_sub hq3, Nat.cast_ofNat] at hcast
    have hm_pos_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    have hmiss_nn : (0 : ℝ) ≤ (miss : ℝ) := Nat.cast_nonneg _
    by_cases hcase : (m : ℝ) * ((q : ℝ) - 1) ≤ (b : ℝ) * ((m : ℝ) + 1)
    · have hbm : (m : ℝ) < (b : ℝ) := by nlinarith
      nlinarith
    · push Not at hcase
      by_cases hsign : (m : ℝ) + 1 - α ≤ 0
      · nlinarith
      · push Not at hsign
        have hstep1 : ((b : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) + 1 - α) <
            ((m : ℝ) * ((q : ℝ) - 1)) * ((m : ℝ) + 1 - α) := by nlinarith
        have hstep2 : 0 < (m : ℝ) * α * ((q : ℝ) - 2 - (m : ℝ)) := mul_pos (mul_pos (by linarith) hα0) (by linarith)
        have hkey : 0 < ((b : ℝ) * α + (miss : ℝ) - (m : ℝ) * α) * ((m : ℝ) + 1) := by
          have hlower : (m : ℝ) * ((q : ℝ) - 1 - α) - (b : ℝ) * ((m : ℝ) + 1 - α) ≤
              (b : ℝ) * α + (miss : ℝ) - (m : ℝ) * α := by linarith
          have hmul : ((m : ℝ) * ((q : ℝ) - 1 - α) - (b : ℝ) * ((m : ℝ) + 1 - α)) * ((m : ℝ) + 1) ≤
              ((b : ℝ) * α + (miss : ℝ) - (m : ℝ) * α) * ((m : ℝ) + 1) := by nlinarith
          have hid : ((m : ℝ) * ((q : ℝ) - 1 - α) - (b : ℝ) * ((m : ℝ) + 1 - α)) * ((m : ℝ) + 1) =
              (m : ℝ) * α * ((q : ℝ) - 2 - (m : ℝ)) +
              (((m : ℝ) * ((q : ℝ) - 1)) * ((m : ℝ) + 1 - α) -
               ((b : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) + 1 - α)) := by ring
          linarith
        nlinarith

/-- Total outdegree sum of any orientation of `G` equals half the degree sum. -/
private lemma orientation_two_mul_sum_outdeg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : StrategyProfile V} (hO : IsOrientation G s) :
    2 * ∑ u : V, (s u).card = ∑ u : V, (openNbr G u).card := by
  have hsum_in : ∑ u : V, (inNbr s u).card = ∑ u : V, (s u).card := by
    calc ∑ u : V, (inNbr s u).card
        = ∑ u : V, ∑ v : V, if u ∈ s v then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => by simp [inNbr]
      _ = ∑ v : V, ∑ u : V, if u ∈ s v then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, (s v).card := by
            refine Finset.sum_congr rfl fun v _ => by simp
  have hsum_deg : ∑ u : V, (openNbr G u).card =
      ∑ u : V, (s u).card + ∑ u : V, (inNbr s u).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (out_add_in_eq_deg hO u).symm
  omega

/-- **Theorem 4 (Exponential PoA Lower Bound via Erdős–Rényi Polarity Graphs).** -/
theorem polarity_graph_poa_lower_bound_proof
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
  intro q
  rcases exists_balanced_orientation (polarityGraph K) with ⟨s₀, hO, hBal⟩
  have hNE₀ : IsPureNE α s₀ := polarity_balanced_isPureNE K hq hO hBal hα0 hα
  have hDiam₀ : HasDiamLeTwo (createdGraph s₀) := by
    rw [hO.2.1]; exact polarityGraph_hasDiamLeTwo K
  have hConn₀ : (createdGraph s₀).Connected := by
    have : Nonempty (PG2 K) := ⟨Sum.inr (Sum.inr ())⟩
    exact connected_of_hasDiamLeTwo hDiam₀
  let e : PG2 K ≃ Fin (q ^ 2 + q + 1) :=
    (Fintype.equivFin (PG2 K)).trans (finCongr (card_PG2 K))
  refine ⟨mapProfile e s₀, mapProfile_isPureNE e hNE₀, mapProfile_connected e hConn₀,
    mapProfile_hasDiamLeTwo e hDiam₀, ?_, ?_⟩
  · intro u
    simp only [mapProfile, Finset.card_map]
    have hdeg := polarityGraph_deg K (e.symm u)
    have hle : (openNbr (polarityGraph K) (e.symm u)).card ≤ q + 1 := by
      rw [hdeg]; split_ifs <;> omega
    have hb := hBal (e.symm u)
    omega
  · rw [socialCost_mapProfile, socialCost_eq_of_hasDiamLeTwo α s₀ hDiam₀]
    have hsum_nat : 2 * ∑ u : PG2 K, (s₀ u).card = q * (q + 1) ^ 2 := by
      rw [orientation_two_mul_sum_outdeg hO, polarityGraph_sum_deg K]
    have hsum_r : 2 * (∑ u : PG2 K, ((s₀ u).card : ℝ)) = (q : ℝ) * ((q : ℝ) + 1) ^ 2 := by
      have hcast : ((2 * ∑ u : PG2 K, (s₀ u).card : ℕ) : ℝ) = ((q * (q + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      push_cast at hcast
      exact hcast
    have hq2q : ((q ^ 2 + q : ℕ) : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) := by push_cast; ring
    rw [hq2q]
    nlinarith

/-- **Theorem 5 (Strict Pure NE Polarity Graphs).** -/
theorem polarity_graph_strict_ne_proof
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : 7 ≤ Fintype.card K)
    {α : ℝ} (hα0 : 0 < α) (hα : α < (Fintype.card K : ℝ) - 1) :
    let q := Fintype.card K
    ∃ s : StrategyProfile (Fin (q ^ 2 + q + 1)),
      IsStrictPureNE α s ∧
      (createdGraph s).Connected ∧
      HasDiamLeTwo (createdGraph s) ∧
      (((q : ℝ) + 1) / 2) * (α * ((q ^ 2 + q : ℕ) : ℝ)) ≤ socialCost α s := by
  intro q
  rcases exists_balanced_orientation (polarityGraph K) with ⟨s₀, hO, hBal⟩
  have hNE₀ : IsStrictPureNE α s₀ := polarity_balanced_isStrictPureNE K hq hO hBal hα0 hα
  have hDiam₀ : HasDiamLeTwo (createdGraph s₀) := by
    rw [hO.2.1]; exact polarityGraph_hasDiamLeTwo K
  have hConn₀ : (createdGraph s₀).Connected := by
    have : Nonempty (PG2 K) := ⟨Sum.inr (Sum.inr ())⟩
    exact connected_of_hasDiamLeTwo hDiam₀
  let e : PG2 K ≃ Fin (q ^ 2 + q + 1) :=
    (Fintype.equivFin (PG2 K)).trans (finCongr (card_PG2 K))
  refine ⟨mapProfile e s₀, mapProfile_isStrictPureNE e hNE₀, mapProfile_connected e hConn₀,
    mapProfile_hasDiamLeTwo e hDiam₀, ?_⟩
  rw [socialCost_mapProfile, socialCost_eq_of_hasDiamLeTwo α s₀ hDiam₀]
  have hsum_nat : 2 * ∑ u : PG2 K, (s₀ u).card = q * (q + 1) ^ 2 := by
    rw [orientation_two_mul_sum_outdeg hO, polarityGraph_sum_deg K]
  have hsum_r : 2 * (∑ u : PG2 K, ((s₀ u).card : ℝ)) = (q : ℝ) * ((q : ℝ) + 1) ^ 2 := by
    have hcast : ((2 * ∑ u : PG2 K, (s₀ u).card : ℕ) : ℝ) = ((q * (q + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    push_cast at hcast
    exact hcast
  have hq2q : ((q ^ 2 + q : ℕ) : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) := by push_cast; ring
  rw [hq2q]
  nlinarith

/-- **Theorem 6 (Arbitrarily Large $\Omega(\sqrt{n})$ PoA for Every Fixed $\alpha > 0$).** -/
theorem exists_large_poa_ne_for_all_alpha_proof
    {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ (n : ℕ) (s : StrategyProfile (Fin n)),
      2 ≤ n ∧
      IsStrictPureNE α s ∧
      (createdGraph s).Connected ∧
      HasDiamLeTwo (createdGraph s) ∧
      M ≤ Real.sqrt ((n : ℝ) - 1) / 2 ∧
      (Real.sqrt ((n : ℝ) - 1) / 2) * (α * ((n : ℝ) - 1)) ≤ socialCost α s := by
  let B : ℕ := max 7 (max (Nat.ceil α + 2) (Nat.ceil (2 * max M 0) + 1))
  rcases Nat.exists_infinite_primes B with ⟨p, hpB, hpPrime⟩
  have : Fact (Nat.Prime p) := ⟨hpPrime⟩
  have hcard_p : Fintype.card (ZMod p) = p := ZMod.card p
  have hp7 : 7 ≤ Fintype.card (ZMod p) := by rw [hcard_p]; omega
  have hαp : α < (Fintype.card (ZMod p) : ℝ) - 1 := by
    rw [hcard_p]
    have hceil : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
    have hle : Nat.ceil α + 2 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpB
    have hle_r : ((Nat.ceil α + 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
    push_cast at hle_r
    linarith
  rcases polarity_graph_strict_ne_proof (ZMod p) hp7 hα hαp with ⟨s₀, hNE₀, hConn₀, hDiam₀, hsc₀⟩
  let e : Fin (Fintype.card (ZMod p) ^ 2 + Fintype.card (ZMod p) + 1) ≃ Fin (p ^ 2 + p + 1) :=
    finCongr (by rw [hcard_p])
  refine ⟨p ^ 2 + p + 1, mapProfile e s₀, ?_, mapProfile_isStrictPureNE e hNE₀,
    mapProfile_connected e hConn₀, mapProfile_hasDiamLeTwo e hDiam₀, ?_, ?_⟩
  · have : 7 ≤ p := by omega
    nlinarith
  · have hp_ge : (2 * max M 0 : ℝ) ≤ (p : ℝ) := by
      have hceil : 2 * max M 0 ≤ (Nat.ceil (2 * max M 0) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (2 * max M 0) + 1 ≤ p :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpB
      have hle_r : ((Nat.ceil (2 * max M 0) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
      push_cast at hle_r
      linarith
    have hsub : ((p ^ 2 + p + 1 : ℕ) : ℝ) - 1 = (p : ℝ) ^ 2 + (p : ℝ) := by push_cast; ring
    rw [hsub]
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hsqrt_ge : (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ 2 + (p : ℝ)) := by
      calc (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) := (Real.sqrt_sq hp_nn).symm
        _ ≤ Real.sqrt ((p : ℝ) ^ 2 + (p : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have hM_le : M ≤ max M 0 := le_max_left M 0
    linarith
  · rw [socialCost_mapProfile]
    have hsc₁ : (((p : ℝ) + 1) / 2) * (α * ((p ^ 2 + p : ℕ) : ℝ)) ≤ socialCost α s₀ := by
      convert hsc₀ using 1
      rw [hcard_p]
    have hsub : ((p ^ 2 + p + 1 : ℕ) : ℝ) - 1 = ((p ^ 2 + p : ℕ) : ℝ) := by push_cast; ring
    rw [hsub]
    have hsqrt_le : Real.sqrt ((p ^ 2 + p : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
      have hnn : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
      rw [Real.sqrt_le_iff]
      refine ⟨hnn, ?_⟩
      push_cast
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      nlinarith
    have hpos_opt : 0 ≤ α * ((p ^ 2 + p : ℕ) : ℝ) := by positivity
    have hmul : (Real.sqrt ((p ^ 2 + p : ℕ) : ℝ) / 2) * (α * ((p ^ 2 + p : ℕ) : ℝ)) ≤
        (((p : ℝ) + 1) / 2) * (α * ((p ^ 2 + p : ℕ) : ℝ)) := by
      nlinarith
    exact le_trans hmul hsc₁

end TwoNMG
