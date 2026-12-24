/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlOrientation
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.LocalGeometry.SVArea
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Foundations.Density
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.OneSidedCurvature.TubeEnergySign

/-!
# The negative divergence of the area-normalized tensor field

§7. The symmetry and radial kernel of the actual Hessian
identify the signed field in the local test with two rotations.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux MeasureTheory Topology
open InnerProductSpace
open scoped ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

theorem band_moment_div_test {S O : Set E3} {F : E3 → E3 → ℝ} {Y : E3 → E3} {d : E3 → ℝ}
    (ht : higherLocalTest S O 1 d 0 (bandHeightFlux F S Y) 0) :
    higherLocalTest S O 1 (fun x => svAreaFactor*d x) 0
      (fun x => svAreaFactor • bandHeightFlux F S Y x) 0 := by
  intro ψ hψ hsub
  obtain ⟨hi,hz⟩ := ht ψ hψ hsub
  have he : higherTestDensity S 1 (fun x => svAreaFactor*d x) 0
      (fun x => svAreaFactor • bandHeightFlux F S Y x) 0 ψ =
      fun x => svAreaFactor * higherTestDensity S 1 d 0 (bandHeightFlux F S Y) 0 ψ x := by
    funext x
    simp only [higherTestDensity,Pi.one_apply,Real.one_rpow,one_mul,real_inner_smul_left,
      mul_add,mul_left_comm]
  rw [he]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,hz,mul_zero]⟩

theorem band_moment_div_rotate {S : Set E3} {F : E3 → E3 → ℝ} {N Y : E3 → E3}
    {x : E3} (hs : embedded_surface S) (hx : x ∈ S)
    (hn : euclideanUnitNormal S x (N x))
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,gapBaseNormal S x x))
    (hh : ∀ z (c : ℝ), F x (c • z) = |c| * F x z) :
    let Z := fun y => svAreaFactor • fluxIntrinsicTensor F S y (Y y)
    ⟪N x,Z x⟫ = 0 ∧
      svAreaFactor • bandHeightFlux F S Y x = bandCurlFlux N (bandCurlFlux N Z) x := by
  intro Z
  obtain ⟨g,hg,hg'⟩ := exists_tangent_equation hs hx
  have hn' : euclideanUnitNormal S x (gapBaseNormal S x x) :=
    hg'.symm ▸ (tube_energy_normal hg).self_of_nhdsWithin hx
  have he : ⟪gapBaseNormal S x x,Z x⟫ = 0 := by
    unfold Z fluxIntrinsicTensor fluxTensor
    rw [real_inner_comm,real_inner_smul_left,toDual_symm_apply,(joP_radial hf hh _).2,mul_zero]
  have hv : ⟪N x,Z x⟫ = 0 := by
    obtain ⟨hu,u,hu',hv⟩ := hn
    obtain ⟨ha,a,ha',hb⟩ := hn'
    have h : N x = gapBaseNormal S x x ∨ N x = -gapBaseNormal S x x := by
      apply ha'.normal_eq_or_eq_neg hu' hx (ν := gapBaseNormal S x x) (η := N x)
      · exact norm_tangentSpace_vectorSpace.trans ha
      · exact norm_tangentSpace_vectorSpace.trans hu
      · rw [mfderiv_eq_fderiv]
        exact hb
      · rw [mfderiv_eq_fderiv]
        exact hv
    rcases h with h | h
    · rwa [h]
    rw [h,inner_neg_left,he,neg_zero]
  refine ⟨hv,?_⟩
  have hp : (joP F (x,gapBaseNormal S x x)).flip (Y x) =
      joP F (x,gapBaseNormal S x x) (Y x) := by
    ext v
    exact joP_symmetric hf v _
  change _ = -tubeCross (N x) (-tubeCross (N x) (Z x))
  rw [← tubeCrossL_apply,map_neg,neg_neg,tubeCrossL_apply,
    tubeCross_cross,hv,real_inner_self_eq_norm_sq,hn.1,one_pow,one_smul,zero_smul,zero_sub]
  rw [bandHeightFlux,hp,smul_neg]
  rfl

end RemovableSingularityLean.Weights
