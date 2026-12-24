/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.WeightLocal
public import RemovableSingularityLean.OrderedLine.OperatorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Locality and conjugation of the edge average

Appendix. Every term with nonzero density sees only
atoms in a fixed multiple of the center radius. This allows a single
truncation of the difference field for the whole row, including the
admitted part of the entering atom.
-/

public section

open Finset MeasureTheory Real

namespace RemovableSingularityLean.OrderedLine

variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y θ t r L J : ℝ} {T : WithTop ℝ}
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Y : Bias → ℝ → ℝ → E} {θmin c : ℝ}

variable (hm : ∀ z ∈ s, 0 < m z) (hne : s.Nonempty) (hθ : 0 < θ)
    (hθ' : θ ≤ 1) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J))
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hJ : 0 ≤ J) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2)
variable (hmin : 0 < θmin) (hlo : θmin ≤ θ) (hx : x ∈ s)
    (hYm : ∀ y ∈ s, y ≠ x → StronglyMeasurable (fun u => Y u x y))
    (hY : ∀ y ∈ s, y ≠ x → ∀ u, ‖Y u x y‖ ≤ 1)

omit [CompleteSpace E] in
private theorem entryMean_sub_local (Z U W : ℝ → E) (a q : ℝ) (u : Bias) (hy : y ∈ s)
    (hw : ∀ z ∈ s, entryTime x z u ≤ entryTime x y u → W z = a • Z z - U z) :
    entryMean s m W x y u q = a • entryMean s m Z x y u q - entryMean s m U x y u q := by
  have he : (∑ z ∈ preceding s x y u, m z • W z) =
      a • (∑ z ∈ preceding s x y u, m z • Z z) - ∑ z ∈ preceding s x y u, m z • U z := by
    rw [smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [hw z hz h.le, smul_sub, smul_comm a]
  unfold entryMean
  rw [he, hw y hy le_rfl]
  module

omit [CompleteSpace E] in
include hm hθ hx hs hmin hlo in
private theorem edgeIntegrand_sub_local (Z U W : ℝ → E) (a : ℝ) (u : Bias)
    (hy : y ∈ s) (hxy : y ≠ x) {q : ℝ} (hq : q ∈ Set.Ioc 0 (m y))
    (hw : ∀ z ∈ s, |x - z| ≤ radiusFactor J θmin * symmetricRadius s m θ L x →
      W z = a • Z z - U z) :
    edgeIntegrand s m k θ Y W x y u q =
      a * edgeIntegrand s m k θ Y Z x y u q - edgeIntegrand s m k θ Y U x y u q := by
  let v := -log (entryMass s m x y u q * entryTime x y u ^ θ)
  by_cases hv : k v = 0
  · have hd : entryDensity s m k θ x y u q = 0 := by
      exact div_eq_zero_iff.mpr (Or.inl hv)
    simp only [edgeIntegrand, hd, zero_mul, mul_zero, sub_zero]
  have h : |v - L| ≤ J := abs_sub_le_iff.mpr
    ⟨by linarith only [(hs hv).2], by linarith only [(hs hv).1]⟩
  have ht := (entry_scale hm hx hθ hmin hlo hy hxy u (Set.Ioc_subset_Icc_self hq) h).2
  have he (z : ℝ) (hz : z ∈ s) (hz' : entryTime x z u ≤ entryTime x y u) :=
    hw z hz ((abs_sub_le_entryTime x z u).trans (hz'.trans ht))
  have hi : W y - entryMean s m W x y u q =
      a • (Z y - entryMean s m Z x y u q) - (U y - entryMean s m U x y u q) := by
    rw [entryMean_sub_local Z U W a q u hy he, he y hy le_rfl]
    module
  unfold edgeIntegrand
  rw [hi, inner_sub_right, real_inner_smul_right]
  ring

include hm hθ hx hk hs hp hmin hlo hYm hY in
theorem edgeAverage_sub_local (T : WithTop ℝ) (Z U W : ℝ → E) (a : ℝ)
    (hw : ∀ z ∈ s, |x - z| ≤ radiusFactor J θmin * symmetricRadius s m θ L x →
      W z = a • Z z - U z) :
    edgeAverage s m k θ T Y W x =
      a * edgeAverage s m k θ T Y Z x - edgeAverage s m k θ T Y U x := by
  let F (A : ℝ → E) (u : Bias) :=
    ∑ y ∈ s with y ≠ x ∧ (entryTime x y u : WithTop ℝ) < T,
      ∫ q in Set.Ioc 0 (m y), edgeIntegrand s m k θ Y A x y u q
  have hi (A : ℝ → E) : Integrable (F A) biasMeasure :=
    integrable_edgeAverage_sum hm hx θ T hk hs hp A hYm hY
  change (∫ u, F W u ∂biasMeasure) =
    a * (∫ u, F Z u ∂biasMeasure) - ∫ u, F U u ∂biasMeasure
  rw [← integral_const_mul, ← integral_sub ((hi Z).const_mul a) (hi U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [F]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
  have hj (A : ℝ → E) := (integrable_edgeIntegrand hm hx θ hk hs hp A hy hxy
    (hYm y hy hxy) (hY y hy hxy)).2 u
  rw [← integral_const_mul, ← integral_sub (Integrable.const_mul (hj Z) a) (hj U)]
  refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
  exact edgeIntegrand_sub_local hm hθ hs hmin hlo hx Z U W a u hy hxy hq hw

include hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hmin hlo hx hYm hY in
/-- Pointwise commutator bound for the actual edge average. -/
theorem edgeAverage_weight_difference {Z : ℝ → E} (hZ : ∀ z ∈ s, ‖Z z‖ ≤ 1) :
    let V := atomWeight hm hθ hT hk hs (c / 2)
    let R := symmetricRadius s m θ L
    let D := radiusFactor J θmin
    |V x * edgeAverage s m k θ T Y Z x -
      edgeAverage s m k θ T Y (fun z => V z • Z z) x| ≤
      2 * (nearbyConstant J D * c * V x * (1 + radiusLoss s hne R θ x)) := by
  intro V R D
  let W := fun z => if |x - z| ≤ D * R x then V x • Z z - V z • Z z else 0
  let C := nearbyConstant J D * c * V x * (1 + radiusLoss s hne R θ x)
  have hD : 0 ≤ D := zero_le_one.trans (one_le_radiusFactor hJ hmin)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (mul_nonneg (nearbyConstant_nonneg hJ hD) hc) (exp_pos _).le)
    (add_nonneg zero_le_one (radiusLoss_nonneg hne R θ hx))
  have hW : ∀ z ∈ s, ‖W z‖ ≤ C := by
    intro z hz
    unfold W
    split
    next hd =>
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hZ z hz)).trans
        (atomWeight_half_nearby hm hne hθ hθ' hT hk hs hp hone hJ hc hc' hx hz hD hd)
    next => rwa [norm_zero]
  have hw : ∀ z ∈ s, |x - z| ≤ D * R x → W z = V x • Z z - V z • Z z :=
    fun z _ h => ite_eq_left h
  have he := edgeAverage_sub_local hm hθ hk hs hp hmin hlo hx hYm hY T Z
    (fun z => V z • Z z) W (V x) hw
  rw [← he, ← Real.norm_eq_abs]
  have hh : 0 ≤ interiorAverage s m k θ T (fun _ => (1 : ℝ)) x := by
    rw [interiorAverage_one hm hx]
    exact integral_nonneg fun u => setIntegral_nonneg (measurableSet_lengthRange T)
      fun t ht => mul_nonneg (hp _) (div_nonneg hθ.le ht.1.le)
  have ha := (le_add_of_nonneg_left hh).trans
    (interiorAverage_one_add_edgeMass_le_one hm hx hθ hT hk hs hp hone)
  exact (norm_edgeAverage_le hm hx θ T hk hs hp hW hYm hY).trans
    (mul_le_of_le_one_left (mul_nonneg zero_le_two hC) ha)

end RemovableSingularityLean.OrderedLine
