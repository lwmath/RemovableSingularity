/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialRatio
public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
import RemovableSingularityLean.LocalGeometry.ChartHorizontalReverse
import RemovableSingularityLean.LocalGeometry.ChartHessian
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.OneSidedCurvature.HigherRoot
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-!
# The corrected radial field and its coefficient

§7. The coefficient uses the transverse Hessian entry
off the critical set and the square root of the determinant on it.
The differential of the correction is taken on the surface.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology NormedSpace
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}

/-- The factor |R| in the polar frame. -/
@[expose] noncomputable def radialSpeed (N : E3 → E3) (x : E3) : ℝ :=
  Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖)^2)

/-- The coefficient multiplying the projected radial field after applying P. -/
@[expose] noncomputable def radialA (F : E3 → E3 → ℝ) (N e : E3 → E3) (x : E3) : ℝ :=
  let P := frameHessian (F x) (N x) (fluxOrientedFrame (N x) (e x))
  if radialSpeed N x = 0 then Real.sqrt P.det else P.det / P 1 1

/-- The correction vanishes wherever the projected radial vector is zero. -/
@[expose] noncomputable def radialG (F : E3 → E3 → ℝ) (N e : E3 → E3) (x : E3) : ℝ :=
  let P := frameHessian (F x) (N x) (fluxOrientedFrame (N x) (e x))
  radialSpeed N x ^ 2 * fluxLogRatio P 0

/-- The field X = R + r ∇g appearing in the contraction and in the pairing. -/
@[expose] noncomputable def radialX (F : E3 → E3 → ℝ) (S : Set E3) (N e : E3 → E3)
    (x : E3) : E3 :=
  ‖x‖⁻¹ • svProj (N x) x + ‖x‖ • gapBaseGradient S (radialG F N e) x

theorem radial_X_tangent {S : Set E3} {N : E3 → E3} (F : E3 → E3 → ℝ) (e : E3 → E3)
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) {x : E3} (hx : x ∈ S) :
    ⟪N x,radialX F S N e x⟫ = 0 := by
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  have he := hN.self_of_nhdsWithin hx
  have ht : ⟪N x,gapBaseGradient S (radialG F N e) x⟫ = 0 := by
    have hu := tube_proj_tangent (hn x hx).1 (gradientWithin (radialG F N e) S x)
    rw [gapBaseGradient, NormedSpace.normalize_eq_self_of_norm_eq_one
      (norm_gapBaseNormal hs hx)]
    rcases tube_local_shape hs hx hg with h | h
    · rw [h.1,← he]
      exact hu
    rw [h.1,← he,gapTangentialGradient_neg]
    exact hu
  rw [radialX,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    tube_proj_tangent (hn x hx).1,ht,mul_zero,mul_zero,add_zero]

theorem radial_frame_bounds {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {x n : E3} (hx : x ∈ U) (hn : ‖n‖ = 1) {E : Fin 2 → E3}
    (he : Orthonormal ℝ E) (ht : ∀ i, ⟪n,E i⟫ = 0) :
    let P := frameHessian (F x) n E
    P.IsSymm ∧ frameElliptic L L⁻¹ P ∧
      L ≤ Real.sqrt P.det ∧ Real.sqrt P.det ≤ L⁻¹ ∧
      ∀ w, ⟪n,w⟫ = 0 → L * ‖w‖^2 ≤ joP F (x,n) w w ∧
        joP F (x,n) w w ≤ L⁻¹ * ‖w‖^2 := by
  intro P
  have hg := hf x hx n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨_,hb,hl⟩ := hell x hx n hn
  have hu (w) (hw : ⟪n,w⟫ = 0) :
      L * ‖w‖^2 ≤ joP F (x,n) w w ∧ joP F (x,n) w w ≤ L⁻¹ * ‖w‖^2 := by
    refine ⟨hl w hw,(le_abs_self _).trans ?_⟩
    by_cases hw' : w = 0
    · simp [hw']
    let u := normalize w
    have hu : ‖u‖ = 1 := norm_normalize hw'
    have h := (ordered_mixed_of_mixed_derivatives_bounded hg hb (fun _ => u)
      (fun _ => hu)).2.2.2.2.1
    rw [iteratedFDeriv_two_apply] at h
    change ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n) (0,u) (0,u)‖ ≤ L⁻¹ at h
    rw [← chart_vertical_hessian (hg.of_le (by decide)),Real.norm_eq_abs] at h
    have hw' : ‖w‖ • u = w := norm_smul_normalize _
    calc
      _ = |joP F (x,n) (‖w‖ • u) (‖w‖ • u)| := by rw [hw']
      _ = |joP F (x,n) u u| * ‖w‖^2 := by
        simp only [map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
        rw [← mul_assoc,mul_comm,← sq]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hp : P.IsSymm := Matrix.IsSymm.ext fun i j => joP_symmetric hg (E j) (E i)
  have hb' : frameElliptic L L⁻¹ P := frameElliptic_of_hessian he ht hu
  obtain ⟨h₁,h₂,_⟩ := higher_det_bounds hL hp hb'
  exact ⟨hp,hb',Real.le_sqrt_of_sq_le h₁,Real.sqrt_le_iff.mpr ⟨by positivity,h₂⟩,hu⟩

theorem radial_A_bounds {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {N e : E3 → E3} {x : E3} (hx : x ∈ U) (hn : ‖N x‖ = 1)
    (he : ‖e x‖ = 1) (ht : ⟪N x,e x⟫ = 0) :
    L ≤ radialA F N e x ∧ radialA F N e x ≤ L⁻¹ := by
  obtain ⟨ho,hu⟩ := flux_oriented_frame hn he ht
  obtain ⟨hp,hb,hρ,hρ',_⟩ := radial_frame_bounds hL hf hell hx hn ho hu
  obtain ⟨_,_,_,hl,hk,_⟩ := flux_phase_derivatives hL hp hb 0
  simp only [fluxRotD,frameQuadratic,Real.sin_zero,Real.cos_zero] at hl hk
  unfold radialA
  dsimp only
  split
  · exact ⟨hρ,hρ'⟩
  simpa [frameQuadratic] using And.intro hl hk

end RemovableSingularityLean.StableRemoval
