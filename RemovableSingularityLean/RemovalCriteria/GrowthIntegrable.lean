/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.LocalGeometry.SVLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Integrability of the weighted cutoff energies

§3. All radial powers are evaluated away from the origin
on the support, including the derivative terms of the cutoff.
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

theorem growth_integrable {S W : Set E3} {ζ : E3 → ℝ}
    (hS : embedded_surface S) (hp : proper_in S P₀)
    (ho : IsOpen W) (hw : W ⊆ P₀) (hμ : μ (S ∩ W) < ⊤)
    (hζ : ContDiff ℝ 1 ζ) (hk : HasCompactSupport ζ) (ht : tsupport ζ ⊆ W) (t : ℝ) :
    let M := S ∩ W
    IntegrableOn (fun x => ‖x‖ ^ t * ζ x ^ 2) M μ ∧
    IntegrableOn (fun x => ‖x‖ ^ t * gapBaseCurvature S x ^ 2 * ζ x ^ 2) M μ ∧
    IntegrableOn (fun x => ‖x‖ ^ t * ‖gapBaseGradient S ζ x‖ ^ 2) M μ ∧
    IntegrableOn (fun x => ‖x‖ ^ t * |ζ x| * ‖gapBaseGradient S ζ x‖) M μ := by
  intro M
  have hm : MeasurableSet M := (measurableSet_gap_surface hS).inter ho.measurableSet
  have hpow : ContinuousOn (fun x : E3 => ‖x‖ ^ t) M :=
    continuous_norm.continuousOn.rpow_const
      (fun _ hx => Or.inl (norm_ne_zero_iff.mpr (hp.1 hx.1).2))
  have hi {v : E3 → ℝ} (hc : ContinuousOn v M)
      (hv : ∀ x ∈ M, x ∉ tsupport ζ → v x = 0) : IntegrableOn v M μ :=
    sv_integrable hm hμ hc (hp.isCompact_inter hk (ht.trans hw)) (inter_subset_inter_right S ht)
      (fun x hx hne => ⟨hx.1,Classical.byContradiction fun h => hne (hv x hx h)⟩)
  have hc : ContinuousOn ζ M := hζ.continuous.continuousOn
  have hκ : ContinuousOn (gapBaseCurvature S) M :=
    (continuousOn_gapBaseCurvature hS).mono inter_subset_left
  have hg : ContinuousOn (gapBaseGradient S ζ) M :=
    (higher_gradient_continuous hS hζ).mono inter_subset_left
  refine ⟨hi (hpow.mul (hc.pow 2)) ?_,hi ((hpow.mul (hκ.pow 2)).mul (hc.pow 2)) ?_,
    hi (hpow.mul (hg.norm.pow 2)) ?_,hi ((hpow.mul hc.abs).mul hg.norm) ?_⟩
  all_goals
    intro x hx h
    obtain ⟨f,hf⟩ := hS x hx.1
    have hz : gapBaseGradient S ζ x = 0 := by
      rw [higher_gradient_local hS hx.1 hf (hζ.differentiable one_ne_zero x)]
      simp [gradient,fderiv_of_notMem_tsupport ℝ h]
    simp only [image_eq_zero_of_notMem_tsupport h,hz,norm_zero,abs_zero,mul_zero,zero_pow,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]

end RemovableSingularityLean.RemovalCriteria
