/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeMeasurable
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Integrability of the two terms in the defect estimate

§4. Bound the defect, tilt and height on the compact relative
support of the cutoff. Both the cutoff and its surface gradient
vanish elsewhere in the open window, so the cutoff energy controls
the two integrands there as well.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

private theorem tube_compact_multiplier {M K : Set E3} {u v : E3 → ℝ} {C : ℝ}
    (hm : MeasurableSet M) (hu : IntegrableOn u M μ)
    (hz : ∀ x ∈ M, x ∉ K → u x = 0)
    (hv : AEMeasurable v ((μ).restrict M)) (hb : ∀ x ∈ K, ‖v x‖ ≤ C) :
    IntegrableOn (fun x => u x * v x) M μ := by
  refine (hu.norm.mul_const C).mono' (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hm] with x hx
  by_cases hk : x ∈ K
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x hk) (norm_nonneg _)
  · simp [hz x hx hk]

/-- The window terms are integrable whenever the cutoff energy is.
The choice at a perpendicular tie only needs to be measurable. -/
theorem tube_tilt_integral {S U W : Set E3} {e : E3} {w ζ : E3 → ℝ}
    (hs : embedded_surface S) (hSU : S ⊆ U) (he : ‖e‖ = 1)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e))
    (hl : ∀ x ∈ U, ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1)
    (hmeas : MeasurableSet (S ∩ W)) (hoW : IsOpen W)
    (hk : HasCompactSupport ((S ∩ W).domRestrict ζ))
    (hζ : ∃ K, LipschitzOnWith K ζ (S ∩ W))
    (hi : IntegrableOn (fun y => ‖gapBaseGradient S ζ y‖ ^ 2 + ζ y ^ 2) (S ∩ W) μ) :
    IntegrableOn (fun y => ζ y ^ 2 *
      tubeDefect S (leafNormal (graphHeight e w)) (tubeReference e w) y ^ 2) (S ∩ W) μ ∧
    IntegrableOn (fun y => (ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) *
      (tubeTilt S e w y ^ 2 + graphHeight e w y ^ 2)) (S ∩ W) μ := by
  let K := Subtype.val '' tsupport ((S ∩ W).domRestrict ζ)
  have hc : IsCompact K := hk.isCompact.image continuous_subtype_val
  have hK : K ⊆ S := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property.1
  have hz (x) (hx : x ∈ S ∩ W) (hx' : x ∉ K) : ζ x = 0 := by
    by_contra hn
    exact hx' ⟨⟨x,hx⟩,subset_tsupport _ hn,rfl⟩
  have hd (x) (hx : x ∈ S ∩ W) (hx' : x ∉ K) : gapBaseGradient S ζ x = 0 := by
    have h : ζ =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        (hoW.eventually_mem hx.2).filter_mono nhdsWithin_le_nhds,
        (hc.isClosed.isOpen_compl.eventually_mem hx').filter_mono nhdsWithin_le_nhds]
          with y hy hyW hyK
      exact hz y ⟨hy,hyW⟩ hyK
    simp only [gapBaseGradient, gapTangentialGradient, gradientWithin,
      h.fderivWithin_eq_of_mem hx.1, fderivWithin_const_apply, map_zero, inner_zero_right,
      zero_smul, sub_zero]
  let D := tubeDefect S (leafNormal (graphHeight e w)) (tubeReference e w)
  let B := fun y => tubeTilt S e w y ^ 2 + graphHeight e w y ^ 2
  constructor
  · obtain ⟨_,hL⟩ := hζ
    have hiζ : IntegrableOn (fun y => ζ y ^ 2) (S ∩ W) μ := by
      refine Integrable.mono' hi ((hL.continuousOn.pow 2).aestronglyMeasurable hmeas) ?_
      exact Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_add_of_nonneg_left (sq_nonneg _)
    have hD : AEMeasurable D ((μ).restrict (S ∩ W)) :=
      (tube_defect_measurable hs hSU he hw hl).2.mono_measure
        (Measure.restrict_mono_set _ inter_subset_left)
    obtain ⟨C,hC⟩ := weight_defect_compact (leafNormal (graphHeight e w)) hs hSU
      (weight_reference he hw hl) K hc hK
    refine tube_compact_multiplier (K := K) (C := C ^ 2) hmeas hiζ
      (fun x hx hx' => by simp [hz x hx hx']) (hD.pow_const 2) ?_
    intro x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((hC x hx).trans (le_abs_self C))
  · have hf := (weight_tilt hs he (fun x hx => hw x (hSU hx))
      (fun x hx => hl x (hSU hx)) 0).1
    have hh : ContinuousOn (graphHeight e w) S := fun x hx =>
      (graphHeight_jet_bounds he (hw x (hSU hx)) (hl x (hSU hx)) le_rfl).1.continuousAt
        |>.continuousWithinAt
    have hB : ContinuousOn B S := (hf.pow 2).add (hh.pow 2)
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hB.mono hK)
    have hi' : IntegrableOn (fun y => ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) (S ∩ W) μ := by
      simpa only [add_comm] using hi
    refine tube_compact_multiplier hmeas hi' ?_ ((hB.mono inter_subset_left).aemeasurable hmeas) hC
    intro x hx hx'
    simp [hz x hx hx',hd x hx hx']

end RemovableSingularityLean.OneSidedCurvature
