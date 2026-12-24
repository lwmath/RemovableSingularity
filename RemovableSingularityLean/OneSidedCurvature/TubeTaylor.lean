/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFluxJet
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic error in the height flux

§4. For the near choice of the surface normal, the
segment to the reference normal stays in the half-annulus. Apply
the mean value bound twice to the full flux.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry InnerProductSpace
open scoped RealInnerProductSpace ContDiff

theorem tube_chord {n N z : E3} (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (ha : 0 ≤ ⟪n,N⟫)
    (hz : z ∈ segment ℝ n N) : ‖z‖ ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨a,b,ha',hb,hab,rfl⟩ := hz
  constructor
  · have h : (0 : ℝ) ≤ a * (b * ⟪n,N⟫) := by positivity
    have hu := norm_add_sq_real (a • n) (b • N)
    rw [norm_smul,norm_smul,hn,hN,mul_one,mul_one,Real.norm_of_nonneg ha',
      Real.norm_of_nonneg hb,real_inner_smul_left,real_inner_smul_right] at hu
    nlinarith only [h,hu,sq_nonneg (a-b),congrArg (fun z : ℝ => z ^ 2) hab,
      norm_nonneg (a • n + b • N)]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,hn,hN,mul_one,mul_one,Real.norm_of_nonneg ha',
    Real.norm_of_nonneg hb,hab]

theorem tube_taylor {F : E3 → E3 → ℝ} {x n N : E3} {C r : ℝ}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (hp : 0 < F x n)
    (hn : ‖n‖ = 1) (hN : ‖N‖ = 1) (ha : 0 ≤ ⟪n,N⟫) (hC : 0 < C) :
    let W := fun z => tubeFlux (F x) r z n
    (∀ z : E3, ‖z‖ ∈ Icc (1 / 2 : ℝ) 1 →
      ContDiffAt ℝ 2 W z ∧ ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ C) →
    ‖W N - (toDual ℝ E3).symm (joP F (x,n) (r • N - ⟪n,r • N⟫ • n))‖ ≤
      2 * C * ‖N - ⟪n,N⟫ • n‖ ^ 2 := by
  intro W hw
  have h (z) (hz : z ∈ segment ℝ n N) := hw z (tube_chord hn hN ha hz)
  have hc : Convex ℝ (segment ℝ n N) := convex_segment n N
  have hs := left_mem_segment ℝ n N
  have hd (z) (hz : z ∈ segment ℝ n N) :
      ‖fderiv ℝ W z - fderiv ℝ W n‖ ≤ C * ‖N - n‖ := by
    refine (hc.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ W)
      (fun y hy => ((h y hy).1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      (fun y hy => (h y hy).2) hs hz).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hC.le
  have hrem := hc.norm_image_sub_le_of_norm_fderiv_le' (f := W)
    (fun z hz => (h z hz).1.differentiableAt (by decide)) hd hs (right_mem_segment ℝ n N)
  have hz : joP F (x,n) n = 0 := by
    ext v
    exact (joP_radial hg hh v).1
  obtain ⟨h₀,hjet⟩ := tube_flux_jet hg hh hp r
  have hder : fderiv ℝ W n (N - n) =
      (toDual ℝ E3).symm (joP F (x,n) (r • N - ⟪n,r • N⟫ • n)) := by
    rw [show W = fun z => tubeFlux (F x) r z n from rfl,hjet,
      map_sub (joP F (x,n)),map_sub (joP F (x,n)),map_smul (joP F (x,n)),
      map_smul (joP F (x,n)),hz,smul_zero,sub_zero,sub_zero,map_smul]
  rw [show W n = 0 from h₀,sub_zero,hder,mul_assoc,← sq] at hrem
  refine hrem.trans ?_
  rw [mul_comm 2 C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [norm_sub_sq_real,norm_sub_sq_real,hn,hN,norm_smul,hn,Real.norm_eq_abs,
    mul_one,sq_abs,real_inner_smul_right,real_inner_comm n N]
  have hu := real_inner_le_norm n N
  rw [hn,hN,mul_one] at hu
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hu)]

end RemovableSingularityLean.OneSidedCurvature
