/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAbsoluteHeight
public import RemovableSingularityLean.IntrinsicFlux.FluxPatchNorms
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic derivative on a noncoincident sheet

§5. The real logarithm of the signed
implicit lift agrees with the logarithm of the distance on
the surface. Project the ambient derivative onto the tangent plane.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_log_height {S U : Set E3} {p : E3} {ν : E3 → E3} {f g : E3 → ℝ}
    (hs : embedded_surface S) (hp : p ∈ U) (hu : U ⊆ S) (ho : ∀ z ∈ U, U ∈ 𝓝[S] z)
    (hν : ∀ᶠ z in 𝓝[S] p, euclideanUnitNormal S z (ν z))
    (hg : ContDiffAt ℝ 1 g p) (he : g =ᶠ[𝓝[S] p] f) (hn : f p ≠ 0) :
    let w := fun z => f z • ν z
    ‖gapBaseGradient S g p‖ = ‖w p‖ * ‖gapLogGradient U w p‖ := by
  intro w
  have hn' : g p ≠ 0 := (he.self_of_nhdsWithin (hu hp)).symm ▸ hn
  have hnorm : ‖w p‖ = |g p| := by
    rw [he.self_of_nhdsWithin (hu hp)]
    simp [w,norm_smul,(hν.self_of_nhdsWithin (hu hp)).1]
  have hw : 0 < ‖w p‖ := hnorm.symm ▸ abs_pos.mpr hn'
  have heq : (fun z => Real.log ‖w z‖) =ᶠ[𝓝[S] p] (fun z => Real.log (g z)) := by
    filter_upwards [hν,he] with z h hz
    simp [w,norm_smul,h.1,hz]
  have hlog : gapBaseGradient U (fun z => Real.log ‖w z‖) p =
      gapBaseGradient S (fun z => Real.log (g z)) p := by
    rw [(flux_patch_norms hs hp hu ho).2]
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,heq.fderivWithin_eq_of_mem (hu hp)]
  obtain ⟨G,hG⟩ := hs p (hu hp)
  have hg' := hg.differentiableAt one_ne_zero
  have hder := hg'.hasFDerivAt.log hn'
  have hgrad : gradient (fun z => Real.log (g z)) p = (g p)⁻¹ • gradient g p := by
    rw [gradient,gradient,hder.fderiv,map_smul]
  rw [gapLogGradient,ite_eq_left hw,hlog,higher_gradient_local hs (hu hp) hG hder.differentiableAt,
    higher_gradient_local hs (hu hp) hG hg',hgrad,real_inner_smul_right,mul_smul,
    ← smul_sub,hnorm,norm_smul,Real.norm_eq_abs,abs_inv,← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hn'),one_mul]

end RemovableSingularityLean.IntrinsicFlux
