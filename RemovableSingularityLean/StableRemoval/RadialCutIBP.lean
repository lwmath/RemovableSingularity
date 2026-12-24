/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialScalar
public import RemovableSingularityLean.StableRemoval.RadialCutValue
public import RemovableSingularityLean.StableRemoval.RadialLipDifferentiable
public import RemovableSingularityLean.StableRemoval.RadialSubstitution
import RemovableSingularityLean.LocalGeometry.LogGapCutoff
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Testing with the regularized radial coefficient

§7. The scalar f² aₜ is Lipschitz with compact support.
Its tangential differential splits into the test derivative and the
coefficient derivative, giving the three terms with their actual signs.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ

/-- The full radial divergence density for a scalar coefficient. -/
@[expose] noncomputable def radialDivergence (S : Set E3) (N e : E3 → E3)
    (a f : E3 → ℝ) (x : E3) : ℝ :=
  radialTest S N a f x + 2 * (f x^2 * a x * (⟪x,N x⟫/‖x‖)^2) + radialDrift S N e a f x

private theorem radial_divergence_point {S : Set E3} {N e : E3 → E3} {f a : E3 → ℝ}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y)) {x : E3} (hx : x ∈ S) (hx' : x ≠ 0)
    (hf : DifferentiableWithinAt ℝ f S x) (ha : DifferentiableWithinAt ℝ a S x) :
    let E := fluxOrientedFrame (N x) (e x)
    let T := ∑ i, ⟪E i,svShape S N x (E i)⟫
    let u := fun y => f y^2 * a y
    ⟪x,gapBaseGradient S u x⟫ + u x * (2 * (⟪x,N x⟫/‖x‖)^2 - T * ⟪x,N x⟫) =
      radialDivergence S N e a f x := by
  intro E T u
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  have he := hN.self_of_nhdsWithin hx
  have ht : ⟪N x,gapBaseGradient S u x⟫ = 0 := by
    have hu := tube_proj_tangent (hn x hx).1 (gradientWithin u S x)
    rw [gapBaseGradient,NormedSpace.normalize_eq_self_of_norm_eq_one (norm_gapBaseNormal hs hx)]
    rcases tube_local_shape hs hx hg with h | h
    · rw [h.1,← he]; exact hu
    rw [h.1,← he,gapTangentialGradient_neg]
    exact hu
  have hv : ⟪gapLocalNormal g x,svProj (N x) x⟫ = 0 := by
    rw [← he,tube_proj_tangent (hn x hx).1]
  have hproj : ⟪x,gapBaseGradient S u x⟫ =
      ⟪gapBaseGradient S u x,svProj (N x) x⟫ := by
    change _ = ⟪gapBaseGradient S u x,x - ⟪N x,x⟫ • N x⟫
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm (N x) _,ht,mul_zero,
      sub_zero,real_inner_comm]
  have hd := hf.hasFDerivWithinAt
  have hu := (hd.mul hd).mul ha.hasFDerivWithinAt
  have hprod : ⟪gapBaseGradient S u x,svProj (N x) x⟫ =
      f x^2 * ⟪gapBaseGradient S a x,svProj (N x) x⟫ +
      2 * f x * a x * ⟪gapBaseGradient S f x,svProj (N x) x⟫ := by
    have h := radial_gradient_apply hs hx hg hv hu
    have hu' : u = f*f*a := by funext y; simp [u,sq]
    rw [hu',h,radial_gradient_apply hs hx hg hv ha.hasFDerivWithinAt,
      radial_gradient_apply hs hx hg hv hd]
    simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  have htest : radialTest S N a f x =
      2*f x*a x * ⟪gapBaseGradient S f x,svProj (N x) x⟫ := by
    rw [radialTest,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc ‖x‖,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx')]
    ring
  rw [hproj,hprod,radialDivergence,htest]
  unfold T E u radialDrift
  ring

theorem radial_cut_ibp {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (he : ∀ y ∈ S, ‖e y‖ = 1 ∧ ⟪N y,e y⟫ = 0)
    (hγ : ∀ y ∈ S, radialSpeed N y • (‖y‖ • tubeCross (N y) (e y)) = tubeCross (N y) y)
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    {t : ℝ} (ht : 0 < t) :
    let a := radialCutA F N e t
    let V := radialDivergence S N e a f
    ContinuousOn a S ∧ IntegrableOn V S μ ∧ (∫ x in S, V x ∂μ) = 0 := by
  intro a V
  have hext (x) (hx : x ∈ S) := radial_cut_extension hL hf hell ht hs hc hn he hγ
    hx (hp.1 hx).1 (hp.1 hx).2
  have ha (x) (hx : x ∈ S) : DifferentiableWithinAt ℝ a S x := by
    obtain ⟨b,hb,h⟩ := hext x hx
    exact (hb.differentiableAt one_ne_zero).differentiableWithinAt.congr_of_eventuallyEq_of_mem h hx
  have hpos (x) (hx : x ∈ S) : 0 < a x := hL.trans_le
    (radial_cut_value hL hf hell (hp.1 hx).1 (hn x hx).1 (he x hx).1 (he x hx).2 t).1
  have hlocal : LocallyLipschitzOn S (fun x => (a x)⁻¹) := by
    intro x hx
    obtain ⟨b,hb,h⟩ := hext x hx
    have hx' : b x ≠ 0 := by rw [← h.self_of_nhdsWithin hx]; exact (hpos x hx).ne'
    obtain ⟨K,s,hs',hK⟩ := (hb.inv hx').exists_lipschitzOnWith
    refine ⟨K,s ∩ {y | a y = b y},inter_mem (mem_nhdsWithin_of_mem_nhds hs') h,?_⟩
    intro y hy z hz
    change edist (a y)⁻¹ (a z)⁻¹ ≤ _
    rw [show a y = b y from hy.2,show a z = b z from hz.2]
    exact hK hy.1 hz.1
  obtain ⟨K,hK⟩ := hl
  obtain ⟨hu,hl'⟩ := gap_test_admissible (Subset.refl S) (by simp) hK hk hlocal
    (fun x hx => inv_pos.mpr (hpos x hx))
  simp only [div_inv_eq_mul] at hu hl'
  obtain ⟨hi,hz⟩ := radial_scalar_ibp hs hp hc hn he hl' hu
  have heq : ∀ᵐ x ∂(μ).restrict S,
      let E := fluxOrientedFrame (N x) (e x)
      let T := ∑ i, ⟪E i,svShape S N x (E i)⟫
      let u := fun y => f y^2 * a y
      ⟪x,gapBaseGradient S u x⟫ + u x * (2 * (⟪x,N x⟫/‖x‖)^2 - T * ⟪x,N x⟫) = V x := by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),
      radial_lip_differentiable hs hc hn ⟨K,hK⟩] with x hx hd
    exact radial_divergence_point hs hc hn hx (hp.1 hx).2 hd (ha _ hx)
  exact ⟨fun x hx => (ha x hx).continuousWithinAt,hi.congr heq,(integral_congr_ae heq).symm.trans hz⟩

end RemovableSingularityLean.StableRemoval
