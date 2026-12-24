/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Two cutoff bounds for the slab energy

§4. Include the normalized squared tilt in the
defect estimate. This also pays for the low-height energy used
to measure a neighborhood of the large-tilt set.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

theorem tube_slab_energy {M V : Set E3} {H f D : E3 → ℝ} {a b ε t η : ℝ} {W : ℝ≥0∞}
    (hm : MeasurableSet M) (hsub : M ⊆ V) (hf : ContinuousOn f M)
    (hf' : ∀ x ∈ M, f x ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hη : 0 < η)
    (hd : (∫⁻ y in M, E (D y ^ 2) ∂μ) ≤ E (a / t ^ 2) *
      ((∫⁻ y in V, E (f y ^ 2) ∂μ) + E (ε ^ 2) * W))
    (hl : (∫⁻ y in V, E (f y ^ 2) ∂μ) ≤ E (b * ε ^ 2 / t ^ 2) * W) :
    (∫⁻ y in M, tubeRayEnergy H f D t η y ∂μ) ≤
      E ((a * (b + 1) + b) * ε ^ 2 / t ^ 4) * W := by
  have ht' := ht.1
  let G := fun x => E (D x ^ 2)
  let L := fun x => E (1 / t ^ 2) * E (f x ^ 2)
  have hL : AEMeasurable L ((μ).restrict M) :=
    aemeasurable_const.mul ((hf.pow 2).aemeasurable hm).ennreal_ofReal
  have h (x) (hx : x ∈ M) : tubeRayEnergy H f D t η x ≤ G x + L x := by
    unfold tubeRayEnergy G L
    split
    · have hfx : 0 ≤ f x := (hf' x hx).1
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        one_div,inv_mul_eq_div]
      refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
        (sq_nonneg _)))
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' hfx (hf' x hx).2 zero_le_two
        (le_add_of_nonneg_right hη.le)
    exact bot_le
  refine (setLIntegral_mono' hm h).trans ?_
  rw [lintegral_add_right' _ hL]
  have hL' : (∫⁻ x in M, L x ∂μ) ≤ E (1 / t ^ 2) * (E (b * ε ^ 2 / t ^ 2) * W) := by
    unfold L
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right ((lintegral_mono_set hsub).trans hl) _
  refine (add_le_add (hd.trans (mul_le_mul_right (add_le_add hl le_rfl) _)) hL').trans ?_
  rw [← add_mul,← mul_assoc,← mul_assoc,← add_mul,← ENNReal.ofReal_add (by positivity)
    (sq_nonneg ε),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hs : ε ^ 2 ≤ ε ^ 2 / t ^ 2 :=
    le_div_self (sq_nonneg _) (by positivity) (pow_le_one₀ ht'.le ht.2)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs)
    (by positivity : 0 ≤ a / t ^ 2)) le_rfl).trans_eq ?_
  field_simp


end RemovableSingularityLean.OneSidedCurvature
