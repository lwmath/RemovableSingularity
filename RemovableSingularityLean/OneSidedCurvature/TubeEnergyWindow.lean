/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Variation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# An interior window for the tilt energy estimate

§4. Enclose the relative support of the cutoff in a
relatively compact open window. Its tangential gradient also vanishes
outside the window, allowing the energy integrals to be transferred
to the whole surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry MeasureTheory

local notation "μ" => surfaceMeasure E3

variable {S U W : Set E3}

/-- An interior window containing the relative support of the cutoff
and retaining compact support for its restriction. -/
theorem tube_energy_window {ζ : E3 → ℝ} (ho : IsOpen U) (hSU : S ⊆ U)
    (hk : HasCompactSupport (S.domRestrict ζ)) :
    ∃ W : Set E3, IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      HasCompactSupport ((S ∩ W).domRestrict ζ) ∧
      ∀ y ∈ S, y ∉ W → ζ y = 0 ∧ gapBaseGradient S ζ y = 0 := by
  let k := Subtype.val '' tsupport (S.domRestrict ζ)
  have hc : IsCompact k := hk.isCompact.image continuous_subtype_val
  have hm : k ⊆ S := Subtype.coe_image_subset _ _
  have hs y (hy : y ∈ S) (h : ζ y ≠ 0) : y ∈ k :=
    ⟨⟨y,hy⟩,subset_tsupport _ (show (⟨y,hy⟩ : S) ∈ Function.support (S.domRestrict ζ)
      from h),rfl⟩
  obtain ⟨V,hV,hkV,hVU,hcV⟩ := exists_open_between_and_isCompact_closure hc ho (hm.trans hSU)
  refine ⟨V,hV,hcV,hVU,?_,?_⟩
  · have hc' : IsCompact ((Subtype.val : (S ∩ V : Set E3) → E3) ⁻¹' k) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hc
      · exact fun y hy => ⟨⟨y,hm hy,hkV hy⟩,rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact hc' fun y hy => hs y y.property.1 hy
  intro y hy hn
  have hnot : y ∉ k := fun h => hn (hkV h)
  have he : ζ =ᶠ[𝓝[S] y] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hnot)] with z hz hz'
    exact not_ne_iff.mp (mt (hs z hz) hz')
  refine ⟨he.self_of_nhdsWithin hy,?_⟩
  simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hy,
    fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]

/-- Transfer a density vanishing off the window without any regularity
of its boundary. -/
theorem tube_energy_transfer {g : E3 → ℝ} (hm : MeasurableSet S)
    (hz : ∀ y ∈ S, y ∉ W → g y = 0) (hi : IntegrableOn g (S ∩ W) μ) :
    IntegrableOn g S μ ∧ (∫ y in S, g y ∂μ) = ∫ y in S ∩ W, g y ∂μ := by
  have hzero (y) (hy : y ∈ S \ (S ∩ W)) : g y = 0 :=
    hz y hy.1 fun h => hy.2 ⟨hy.1,h⟩
  exact ⟨hi.of_forall_sdiff_eq_zero hm hzero,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm inter_subset_left hzero⟩

end RemovableSingularityLean.OneSidedCurvature
