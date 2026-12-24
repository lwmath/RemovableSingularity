/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialPhysical
import RemovableSingularityLean.OneSidedCurvature.HigherChangeFrame
import RemovableSingularityLean.OneSidedCurvature.HigherLocal
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity of the radial correction on the surface

§7. The moving frame used to take the determinant can be
chosen independently of the polar frame. In the transverse quadratic
form we can use n × x/r directly.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}

/-- No continuity of the polar frame is required, even away from the critical set. -/
theorem radial_G_c1 {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3} (hs : embedded_surface S) (hp : S ⊆ P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x) :
    ContDiffOn ℝ 1 (radialG F N e) S := by
  intro x hx
  obtain ⟨g,hg,hN⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let n := gapLocalNormal g
  obtain ⟨E,hE,hE'⟩ := higher_local_frame hg
  let v := fun y : E3 => ‖y‖⁻¹ • tubeCross (n y) y
  let P := fun y => frameHessian (F y) (n y) (E y)
  let d := fun y => ‖v y‖^2
  let q := fun y => joP F (y,n y) (v y) (v y) / Real.sqrt (P y).det
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 d y ∧ ContDiffAt ℝ 1 q y ∧
      0 ≤ d y ∧ L/L⁻¹ * d y ≤ q y ∧ q y ≤ L⁻¹/L * d y := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds (hp hx),
      gap_local_normal_eventually hg,hE.eventually (by simp),hE'] with y hy hy' hyE he'
    have hne : y ≠ 0 := hy.2
    have hu : ‖n y‖ = 1 := hy'.2.1
    have hc' : ContDiffAt ℝ 1 n y := hy'.1
    have hv : ContDiffAt ℝ 1 v y :=
      ((contDiffAt_id.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul
        ((tubeCrossL.contDiff.contDiffAt.comp y hc').clm_apply contDiffAt_id)
    have ht : ⟪n y,v y⟫ = 0 := by
      unfold v
      rw [real_inner_smul_right,real_inner_comm]
      simp [EuclideanSpace.inner_eq_star_dotProduct,tubeCross]
    obtain ⟨_,_,hρ,hρ',hb⟩ := radial_frame_bounds hL hf hell hy.1 hu he'.2.1 he'.2.2
    obtain ⟨h₁,h₂⟩ := hb _ ht
    have hρ₀ : 0 < Real.sqrt (P y).det := hL.trans_le hρ
    have hF := hf y hy.1 _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    have hA' : ContDiffAt ℝ 1 (joP F) (y,n y) := (white_coefficients_smooth hF).fst
    have hA : ContDiffAt ℝ 1 (fun z => joP F (z,n z)) y :=
      hA'.comp (f := fun z => (z,n z)) (g := joP F) y (contDiffAt_id.prodMk hc')
    have hP (i j) : ContDiffAt ℝ 1 (fun z => P z i j) y :=
      (hA.clm_apply (contDiffAt_pi.mp hyE i)).clm_apply (contDiffAt_pi.mp hyE j)
    have hd : ContDiffAt ℝ 1 (fun z => (P z).det) y := by
      simp only [Matrix.det_fin_two]
      exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
    have hr := hd.sqrt (Real.sqrt_pos.mp hρ₀).ne'
    refine ⟨hv.norm_sq ℝ, ((hA.clm_apply hv).clm_apply hv).div hr hρ₀.ne', sq_nonneg _, ?_, ?_⟩
    · rw [div_mul_eq_mul_div]
      exact div_le_div₀ ((mul_nonneg hL.le (sq_nonneg _)).trans h₁) h₁ hρ₀ hρ'
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) h₂ hL hρ
  obtain ⟨s,hsub,ho,hsx⟩ := _root_.mem_nhds_iff.mp hnear
  have hq : ContDiffOn ℝ 1 (radialCorrection d q) s :=
    radial_correction_c1 ho (div_pos hL (inv_pos.mpr hL))
      (fun _ hy => (hsub hy).1.contDiffWithinAt)
      (fun _ hy => (hsub hy).2.1.contDiffWithinAt) (fun _ hy => (hsub hy).2.2)
  refine (hq.contDiffAt (ho.mem_nhds hsx)).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin,hN,mem_nhdsWithin_of_mem_nhds hE'] with y hy hyn he'
  have hu := (hn y hy).1
  obtain ⟨hu₁,hu₂⟩ := flux_oriented_frame hu (he y hy).1 (he y hy).2
  let u := fluxOrientedFrame (N y) (e y)
  let A := frameHessian (F y) (N y) u
  have hny : n y = N y := hyn.symm
  have ht (i) : ⟪N y,E y i⟫ = 0 := by rw [← hny]; exact he'.2.2 i
  obtain ⟨hQ,_,hA⟩ := higher_hessian_change hu hu₁ hu₂ he'.2.1 ht (F y)
  have heq : (P y).det = A.det := by
    unfold P
    rw [hny,hA,higher_det_change hQ]
  have hv : v y = radialSpeed N y • u 1 := by
    have hr := norm_ne_zero_iff.mpr (show y ≠ 0 from (hp hy).2)
    unfold v
    rw [hny,← hγ y hy,smul_comm,inv_smul_smul₀ hr]
    rfl
  have hd : d y = radialSpeed N y ^ 2 := by
    unfold d
    rw [hv,norm_smul,hu₁.1 1,mul_one,Real.norm_eq_abs,sq_abs]
  have hh : q y = radialSpeed N y ^ 2 * A 1 1 / Real.sqrt A.det := by
    unfold q
    rw [hny,heq,hv]
    simp only [map_smul,smul_apply,smul_eq_mul,sq,mul_assoc]
    rfl
  obtain ⟨hA',hb,_⟩ := radial_frame_bounds hL hf hell (hp hy).1 hu hu₁ hu₂
  rw [radialCorrection,hd,hh]
  exact (radial_ratio_frame hL hA' hb (radialSpeed N y)).2.2.1.symm

end RemovableSingularityLean.StableRemoval
