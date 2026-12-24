/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# Localizing the stability inequality for the growth estimate

§3. A cutoff in a smaller window and its tangential
gradient both vanish on the discarded region. The stability constant
is unchanged.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

local notation "B" => ball (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)} : Set E3)

open OneSidedCurvature

theorem growth_local_stab {S W V : Set E3} {C : ℝ} (hS : embedded_surface S)
    (ho : IsOpen W) (hv : V ⊆ W)
    (hstab : ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in S ∩ W, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ W, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) :
    ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x in S ∩ V, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ V, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ) := by
  intro φ hc hk ht
  have H := hstab φ hc hk (ht.trans hv)
  have hM := (measurableSet_gap_surface hS).inter ho.measurableSet
  have hsub : S ∩ V ⊆ S ∩ W := inter_subset_inter_right S hv
  have hz (x) (hx : x ∈ (S ∩ W) \ (S ∩ V)) : φ x = 0 ∧ gapBaseGradient S φ x = 0 := by
    have h : x ∉ tsupport φ := fun h => hx.2 ⟨hx.1.1,ht h⟩
    obtain ⟨f,hf⟩ := hS x hx.1.1
    refine ⟨image_eq_zero_of_notMem_tsupport h,?_⟩
    rw [higher_gradient_local hS hx.1.1 hf (hc.differentiable one_ne_zero x)]
    simp [gradient,fderiv_of_notMem_tsupport ℝ h]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hM hsub
      (fun x hx => by simp [(hz x hx).1]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hM hsub
      (fun x hx => by simp [(hz x hx).1,(hz x hx).2])] at H
  exact H

end RemovableSingularityLean.RemovalCriteria
