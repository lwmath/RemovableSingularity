/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVSurfaceLip
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Restricting compactly supported speeds to one interior window

§2. The relative derivatives of the normal and the speed
are unchanged inside the window. All tests vanish locally on the
surface outside that window, so there is no boundary contribution.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff
open MeasureTheory

variable {S W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}
variable {f : E3 → Fin 2 → E3} {u : E3 → ℝ} {l L : ℝ}
local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "U" => (Ω \ {0})
local notation "M₀" => (S ⊓ U)
local notation "μ" => surfaceMeasure E3

/-- Relatively compact window containing the full relative support. -/
theorem sv_compact_window (N : E3 → E3) (hu : HasCompactSupport ((S ∩ U).domRestrict u)) :
    ∃ W : Set E3, IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      HasCompactSupport ((S ∩ W).domRestrict u) ∧
      ∀ y ∈ M₀, y ∉ W → svJet M₀ N u y = 0 := by
  let k := Subtype.val '' tsupport ((S ∩ U).domRestrict u)
  have hk : IsCompact k := hu.isCompact.image continuous_subtype_val
  have hm : k ⊆ M₀ := Subtype.coe_image_subset M₀ _
  have hs y (hy : y ∈ M₀) (h : u y ≠ 0) : y ∈ k :=
    ⟨⟨y,hy⟩, subset_tsupport _ (show (⟨y,hy⟩ : (S ∩ U : Set E3)) ∈ Function.support
      ((S ∩ U).domRestrict u) from h), rfl⟩
  obtain ⟨V,ho,hV,hsub,hc⟩ := exists_open_between_and_isCompact_closure hk
    (isOpen_ball.sdiff isClosed_singleton) (hm.trans inter_subset_right)
  have hkm : k ⊆ S ∩ V := fun x hx => ⟨(hm hx).1,hV hx⟩
  refine ⟨V,ho,hc,hsub,?_,?_⟩
  · have hc' : IsCompact ((Subtype.val : (S ∩ V : Set E3) → E3) ⁻¹' k) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact hk
      · exact fun y hy => ⟨⟨y,hkm hy⟩,rfl⟩
    refine HasCompactSupport.of_support_subset_isCompact hc' fun x hx => ?_
    exact hs x ⟨x.property.1,hsub (subset_closure x.property.2)⟩ hx
  · intro y hy hn
    refine sv_jet_zero ?_ hy
    have hz : y ∉ k := fun h => hn (hV h)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hz)] with z hzm hzk
    exact not_ne_iff.mp (mt (hs z hzm) hzk)

private theorem sv_compact_inter (hw : closure W ⊆ U) : M₀ ∩ W = S ∩ W := by
  ext y
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hw (subset_closure h.2)⟩,h.2⟩⟩

/-- Relative derivatives in the two domains agree inside the window. -/
theorem sv_compact_local (N : E3 → E3) (u : E3 → ℝ) (ho : IsOpen W)
    (hw : closure W ⊆ U) {y : E3} (hy : y ∈ W) :
    svShape (S ∩ W) N y = svShape M₀ N y ∧
    svJet (S ∩ W) N u y = svJet M₀ N u y := by
  rw [← sv_compact_inter hw]
  simp only [svShape, svJet, gapTangentialGradient, gradientWithin,
    fderivWithin_inter (ho.mem_nhds hy), and_self]

/-- Recover integrability and the value of the full integral from the window. -/
theorem sv_compact_transfer {G H : E3 → ℝ} (hm : MeasurableSet M₀)
    (ho : IsOpen W) (hw : closure W ⊆ U)
    (he : ∀ y ∈ W, G y = H y) (hz : ∀ y ∈ M₀, y ∉ W → G y = 0)
    (hi : IntegrableOn H (S ∩ W) μ) :
    IntegrableOn G M₀ μ ∧ (∫ y in M₀, G y ∂μ) = ∫ y in S ∩ W, H y ∂μ := by
  have h : G =ᵐ[(μ).restrict M₀] W.indicator H := by
    filter_upwards [ae_restrict_mem hm] with y hy
    by_cases h : y ∈ W
    · exact (he y h).trans (indicator_of_mem h _).symm
    · exact (hz y hy h).trans (indicator_of_notMem h _).symm
  constructor
  · rw [IntegrableOn, integrable_congr h, integrable_indicator_iff ho.measurableSet,
      IntegrableOn, Measure.restrict_restrict' hm, inter_comm, sv_compact_inter hw]
    exact hi
  · rw [integral_congr_ae h, integral_indicator ho.measurableSet,
      Measure.restrict_restrict' hm, inter_comm, sv_compact_inter hw]

end RemovableSingularityLean.LocalGeometry
