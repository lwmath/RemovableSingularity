/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAtoms
public import RemovableSingularityLean.LocalGeometry.TangentNormal
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric

/-!
# Pulling back a surface derivative

§6. A map into the surface has tangent differential. The
tangential gradient therefore represents the derivative of the
pullback, with no further projection needed at a retraction point.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter LocalGeometry OneSidedCurvature NormedSpace
open scoped Topology RealInnerProductSpace

variable {S : Set E3} {p : E3 → E3} {x : E3} {f : E3 → ℝ}

theorem band_pullback (hs : embedded_surface S) (hp : DifferentiableAt ℝ p x)
    (hm : ∀ᶠ z in 𝓝 x, p z ∈ S) (hf : DifferentiableWithinAt ℝ f S (p x)) :
    HasFDerivAt (fun z => f (p z))
      ((innerSL ℝ (gapBaseGradient S f (p x))).comp (fderiv ℝ p x)) x := by
  obtain ⟨g, hg, he⟩ := exists_tangent_equation hs hm.self_of_nhds
  have hz : g ∘ p =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    (hm.and (hp.continuousAt.eventually hg.2.2)).mono fun _ h => h.2.mp h.1
  have hc : ContDiffAt ℝ 2 g (p x) := hg.1.contDiffAt
  have hd := (hc.differentiableAt (by decide)).hasFDerivAt.comp x hp.hasFDerivAt
  have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hz
  have ht (w : E3) : ⟪gapLocalNormal g (p x), fderiv ℝ p x w⟫ = 0 :=
    ((gap_local_normal_eventually hg).self_of_nhds.2.2.2 _).mp
      (DFunLike.congr_fun (hd.unique hzero) w)
  have heq : (innerSL ℝ (gapBaseGradient S f (p x))).comp (fderiv ℝ p x) =
      (fderivWithin ℝ f S (p x)).comp (fderiv ℝ p x) := by
    ext w
    change ⟪gapBaseGradient S f (p x), fderiv ℝ p x w⟫ = fderivWithin ℝ f S (p x) (fderiv ℝ p x w)
    rw [gapBaseGradient, gapTangentialGradient, normalize_eq_self_of_norm_eq_one
      (norm_gapBaseNormal hs hm.self_of_nhds), he, inner_sub_left, real_inner_smul_left,
      ht, mul_zero, sub_zero, inner_gradientWithin_left]
  rw [heq]
  exact hf.hasFDerivWithinAt.comp_hasFDerivAt x hp.hasFDerivAt hm

theorem band_pullback_proj (hs : embedded_surface S) (hp : DifferentiableAt ℝ p x)
    (hm : ∀ᶠ z in 𝓝 x, p z ∈ S) (hf : DifferentiableWithinAt ℝ f S (p x))
    (hd : fderiv ℝ p x = svProj (gapBaseNormal S (p x) (p x))) :
    HasFDerivAt (fun z => f (p z)) (innerSL ℝ (gapBaseGradient S f (p x))) x := by
  have h := band_pullback hs hp hm hf
  let n := gapBaseNormal S (p x) (p x)
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hm.self_of_nhds
  have ht : ⟪n, gapBaseGradient S f (p x)⟫ = 0 := by
    rw [gapBaseGradient, normalize_eq_self_of_norm_eq_one hn]
    exact tube_proj_tangent hn (gradientWithin f S (p x))
  have he : (innerSL ℝ (gapBaseGradient S f (p x))).comp (svProj n) =
      innerSL ℝ (gapBaseGradient S f (p x)) := by
    ext w
    change ⟪gapBaseGradient S f (p x), svProj n w⟫ = ⟪gapBaseGradient S f (p x), w⟫
    rw [← tube_proj_inner]
    change ⟪gapBaseGradient S f (p x) - ⟪n, gapBaseGradient S f (p x)⟫ • n, w⟫ = _
    rw [ht, zero_smul, sub_zero]
  rwa [hd, he] at h

end RemovableSingularityLean.Weights
