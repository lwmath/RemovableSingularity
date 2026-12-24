/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.RightEdgeEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of the original edge average to the square-function bound

Appendix. Apply the right-entry estimate
also to the reflection. The estimate for the actual edge average follows
by integrating in the bias against its probability measure.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ θmin C₀ C₁ : ℝ} {u : Bias}

/-- The two quantities that enter the right-entry estimate, in the
original measure and in mass coordinates respectively. -/
@[expose] noncomputable def edgeControl (s : Finset ℝ) (m : ℝ → ℝ) (Z : ℝ → E) : ℝ≥0∞ :=
  ENNReal.ofReal (16 * ∑ x ∈ s, m x * ‖Z x‖ ^ 2) +
    2 * ∑' j : ℤ, eLpNorm (fun ξ => dyadicOsc (massStep s m Z) ξ j) 2 volume ^ 2

private theorem average_square (hm : ∀ x ∈ s, 0 < m x) (F : ℝ → Bias → ℝ)
    (hi : ∀ x ∈ s, Integrable (F x) biasMeasure) {B : ℝ≥0∞}
    (hB : ∀ᵐ u ∂biasMeasure, ENNReal.ofReal (∑ x ∈ s, m x * F x u ^ 2) ≤ B) :
    ENNReal.ofReal (∑ x ∈ s, m x * (∫ u, F x u ∂biasMeasure) ^ 2) ≤ B := by
  by_cases hb : B = ∞
  · rw [hb]
    exact le_top
  let A := fun x => ∫ u, F x u ∂biasMeasure
  let D := ∑ x ∈ s, m x * A x ^ 2
  let G := fun x u => (m x * (2 * A x)) * F x u
  have hi' : ∀ x ∈ s, Integrable (G x) biasMeasure :=
    fun x hx => (hi x hx).const_mul _
  have he : (∫ u, ∑ x ∈ s, G x u ∂biasMeasure) = 2 * D := by
    rw [integral_finsetSum s hi']
    unfold D
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold G A
    rw [integral_const_mul]
    ring
  have hl : ∀ᵐ u ∂biasMeasure, ∑ x ∈ s, G x u ≤ D + B.toReal := by
    filter_upwards [hB] with u hu
    have hn := ENNReal.toReal_mono hb hu
    rw [ENNReal.toReal_ofReal (sum_nonneg
      (fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)))] at hn
    refine le_trans ?_ (add_le_add_right hn D)
    unfold D
    rw [← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    unfold G
    linarith only [mul_nonneg (hm x hx).le (sq_nonneg (A x - F x u))]
  have h := integral_mono_ae (integrable_finsetSum s hi') (integrable_const _) hl
  rw [he, integral_const, probReal_univ, one_smul] at h
  change ENNReal.ofReal D ≤ B
  exact (ENNReal.ofReal_le_ofReal (show D ≤ B.toReal by linarith only [h])).trans_eq
    (ENNReal.ofReal_toReal hb)

private theorem add_square (hm : ∀ x ∈ s, 0 < m x) (A B : ℝ → ℝ) :
    ENNReal.ofReal (∑ x ∈ s, m x * (A x + B x) ^ 2) ≤
      2 * (ENNReal.ofReal (∑ x ∈ s, m x * A x ^ 2) +
        ENNReal.ofReal (∑ x ∈ s, m x * B x ^ 2)) := by
  have hn (F : ℝ → ℝ) : 0 ≤ ∑ x ∈ s, m x * F x ^ 2 :=
    sum_nonneg fun x hx => mul_nonneg (hm x hx).le (sq_nonneg _)
  rw [← ENNReal.ofReal_add (hn A) (hn B), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun x hx => by
    linarith only [mul_nonneg (hm x hx).le (sq_nonneg (A x - B x))]

variable (hm : ∀ z ∈ s, 0 < m z) (hk : ContDiff ℝ 1 k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) (hK : ∀ v, k v ≤ C₀ / J)
    (hder : (∫ t, ‖deriv k t‖) ≤ C₀ / J) (hJ : 1 ≤ J) (hC : 0 ≤ C₁)
    (hθ : 0 < θmin) (hmin : θmin ≤ θ) {T : WithTop ℝ} (hT : 0 < T)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) → ∀ u,
      ‖Y u x y - Y u x z‖ ≤ C₁ * |log (|y - x| / |z - x|)|)

include hm hk hs hp hone hK hder hJ hC hθ hmin hY hLip in
private theorem reflected_right_bound (hu : ∀ x ∈ s, Set.InjOn (fun z => entryTime x z u) s)
    (T : WithTop ℝ) (Z : ℝ → E) :
    let s' := s.image Neg.neg
    let m' := fun z => m (-z)
    let Z' := fun z => Z (-z)
    ENNReal.ofReal (∑ x ∈ s, m x *
      rightEdge s' m' k θ T (reflectField Y) Z' (reflectBias u) (-x) ^ 2) ≤
      ENNReal.ofReal (edgeFactor (C₀ / J) (costBound C₀ C₁ θmin)) * edgeControl s' m' Z' := by
  intro s' m' Z'
  have hm' : ∀ z ∈ s', 0 < m' z := by
    intro z hz
    obtain ⟨z, hzs, rfl⟩ := mem_image.mp hz
    simpa only [m', neg_neg] using hm z hzs
  have hu' : ∀ x ∈ s', Set.InjOn (fun z => entryTime x z (reflectBias u)) s' := by
    intro x hx
    obtain ⟨x, hxs, rfl⟩ := mem_image.mp hx
    exact injOn_entries_reflect (hu x hxs)
  have hY' : ∀ x ∈ s', ∀ y ∈ s', x < y → ‖reflectField Y (reflectBias u) x y‖ ≤ 1 := by
    intro x hx y hy hxy
    obtain ⟨x, hxs, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hys, rfl⟩ := mem_image.mp hy
    simp only [neg_lt_neg_iff, reflectField, reflectBias_reflectBias, neg_neg] at hxy ⊢
    exact hY x hxs y hys hxy.ne u
  have hLip' : ∀ x ∈ s', ∀ y ∈ s', ∀ z ∈ s', x < y → x < z →
      ‖reflectField Y (reflectBias u) x y - reflectField Y (reflectBias u) x z‖ ≤
        C₁ * |log (|y - x| / |z - x|)| := by
    intro x hx y hy z hz hxy hxz
    obtain ⟨x, hxs, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hys, rfl⟩ := mem_image.mp hy
    obtain ⟨z, hzs, rfl⟩ := mem_image.mp hz
    simp only [neg_lt_neg_iff, reflectField, reflectBias_reflectBias, neg_neg, neg_sub_neg]
      at hxy hxz ⊢
    rw [abs_sub_comm x y, abs_sub_comm x z]
    exact hLip x hxs y hys z hzs (Or.inr ⟨hxy, hxz⟩) u
  have he : ENNReal.ofReal (∑ x ∈ s', m' x *
      rightEdge s' m' k θ T (reflectField Y) Z' (reflectBias u) x ^ 2) ≤
      ENNReal.ofReal (edgeFactor (C₀ / J) (costBound C₀ C₁ θmin)) * edgeControl s' m' Z' :=
    sum_sq_rightEdge_le hm' hu' hk hs hp hone hK hder hJ hC hθ hmin T
      (reflectField Y) hY' hLip' Z'
  simpa only [s', sum_image neg_injective.injOn, m', neg_neg] using he

include hm hk hs hp hone hK hder hJ hC hθ hmin hT hY hLip in
/-- The full reduction of `l:raw` to `l:osc` for the actual edge
operator. All exceptional biases and the integration over them are
handled here. The two square functions are for the field and its
reflection in mass coordinates. -/
theorem sum_sq_edgeAverage_le (hYm : ∀ x ∈ s, ∀ y ∈ s, y ≠ x →
    StronglyMeasurable (fun u => Y u x y)) (Z : ℝ → E) :
    ENNReal.ofReal (∑ x ∈ s, m x * edgeAverage s m k θ T Y Z x ^ 2) ≤
      2 * ENNReal.ofReal (edgeFactor (C₀ / J) (costBound C₀ C₁ θmin)) *
        (edgeControl s m Z +
          edgeControl (s.image Neg.neg) (fun z => m (-z)) (fun z => Z (-z))) := by
  let F := fun x u => ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
    ∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y Z x y u q
  have hi : ∀ x ∈ s, Integrable (F x) biasMeasure :=
    fun x hx => integrable_edgeAverage_sum hm hx θ T hk.continuous hs hp Z (hYm x hx) (hY x hx)
  refine average_square hm F hi ?_
  filter_upwards [ae_all_entries s hT] with u hu
  let R := rightEdge s m k θ T Y Z u
  let A := fun x => rightEdge (s.image Neg.neg) (fun z => m (-z)) k θ T
    (reflectField Y) (fun z => Z (-z)) (reflectBias u) (-x)
  have he (x : ℝ) : F x u = R x + A x :=
    edge_sum_eq_right_add_reflected s m k θ T Y Z x u
  have hr := sum_sq_rightEdge_le hm hu hk hs hp hone hK hder hJ hC hθ hmin T Y
    (fun x hx y hy h => hY x hx y hy h.ne' u)
    (fun x hx y hy z hz h h' => hLip x hx y hy z hz (Or.inl ⟨h, h'⟩) u) Z
  have hl := reflected_right_bound hm hk hs hp hone hK hder hJ hC hθ hmin Y hY hLip hu T Z
  simp only [he]
  refine (add_square hm R A).trans ?_
  rw [mul_assoc, mul_add (ENNReal.ofReal _)]
  exact mul_le_mul_right (add_le_add hr hl) _

end RemovableSingularityLean.OrderedLine
