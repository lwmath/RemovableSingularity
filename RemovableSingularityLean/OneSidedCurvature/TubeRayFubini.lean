/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Integrating the endpoint bound on a polar cell

§4. A radial section has length at most T. The constant
term contributes only on the angular interval of length 2π. Both
densities are extended by zero before applying Tonelli's theorem,
so measurability on the cell suffices.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory
open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem tube_ray_fubini {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ≥0∞}
    {T : ℝ} {B : ℝ≥0∞} (hT : 0 < T) (hD : MeasurableSet D)
    (hf : AEMeasurable f (volume.restrict D)) (hg : AEMeasurable g (volume.restrict D))
    (h : ∀ q ∈ D, q.1 ∈ Ioc 0 T ∧ q.2 ∈ Ioc (-Real.pi) Real.pi ∧
      f q ≤ E T * (E 4 + B * ∫⁻ r in {r | (r,q.2) ∈ D}, g (r,q.2))) :
    (∫⁻ q in D, f q) ≤ E (T ^ 2) * (E (8 * Real.pi) + B * ∫⁻ q in D, g q) := by
  let c := (Ioc (-Real.pi) Real.pi).indicator (fun _ => E 4)
  let G := fun θ : ℝ => ∫⁻ r, D.indicator g (r,θ)
  have hc : Measurable c := measurable_const.indicator measurableSet_Ioc
  have hc' : (∫⁻ θ, c θ) = E (8 * Real.pi) := by
    unfold c
    rw [lintegral_indicator_const measurableSet_Ioc,Real.volume_Ioc,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  have hG (θ : ℝ) : G θ = ∫⁻ r in {r | (r,θ) ∈ D}, g (r,θ) := by
    have hm : MeasurableSet {r | (r,θ) ∈ D} :=
      hD.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator hm]
    apply lintegral_congr
    intro r
    by_cases hr : (r,θ) ∈ D <;> simp [hr]
  have hray (θ : ℝ) : (∫⁻ r, D.indicator f (r,θ)) ≤ E (T ^ 2) * (c θ + B * G θ) := by
    refine le_trans (b := ∫⁻ r, (Ioc 0 T).indicator
      (fun _ => E T * (c θ + B * G θ)) r) (lintegral_mono ?_) ?_
    · intro r
      dsimp only
      by_cases hr : (r,θ) ∈ D
      · obtain ⟨ht,hθ,hf'⟩ := h (r,θ) hr
        rw [indicator_of_mem hr,indicator_of_mem (show r ∈ Ioc 0 T from ht),
          show c θ = E 4 from indicator_of_mem hθ _,hG]
        exact hf'
      rw [indicator_of_notMem hr]
      exact bot_le
    rw [lintegral_indicator_const measurableSet_Ioc,Real.volume_Ioc,sub_zero,
      mul_right_comm,← ENNReal.ofReal_mul hT.le,sq]
  have hf' : AEMeasurable (D.indicator f) (volume.prod volume) :=
    (aemeasurable_indicator_iff hD).mpr hf
  have hg' : AEMeasurable (D.indicator g) (volume.prod volume) :=
    (aemeasurable_indicator_iff hD).mpr hg
  rw [← lintegral_indicator hD,← lintegral_indicator hD,Measure.volume_eq_prod,
    lintegral_prod_symm _ hf',lintegral_prod_symm _ hg']
  refine (lintegral_mono hray).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hc,hc',
    lintegral_const_mul'' B (show AEMeasurable G volume from hg'.lintegral_prod_left')]

end RemovableSingularityLean.OneSidedCurvature
