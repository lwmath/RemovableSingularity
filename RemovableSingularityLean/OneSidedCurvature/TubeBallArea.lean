/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentScale
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.RemovalCriteria.WhiteDilationGraph
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.NormNum

/-!
# Area inside an intrinsic ball with controlled curvature

§4. A uniform tangent disk lies inside the intrinsic ball.
Its projection is one-Lipschitz and covers a planar disk with radius
a fixed fraction of the given scale. Scaling that disk gives the
quadratic lower bound without any area hypothesis.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal NNReal Pointwise

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal

theorem tube_ball_dilation {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    surfaceMeasure Plane (ball 0 (ρ * r)) = E (r ^ 2) * surfaceMeasure Plane (ball 0 ρ) := by
  have he : ball (0 : Plane) (ρ * r) = r • ball (0 : Plane) ρ := by
    rw [_root_.smul_ball hr.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
  rw [he,surfaceMeasure,smul_apply,smul_apply,
    Measure.hausdorffMeasure_smul₀ (by norm_num) hr.ne',NNReal.rpow_two,ENNReal.smul_def,
    ENNReal.coe_nnreal_eq,NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,abs_of_pos hr,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem tube_ball_area : ∃ c : ℝ, 0 < c ∧ ∀ {S K : Set E3} {x : E3} {r : ℝ},
    embedded_surface S → x ∈ S → IsCompact K → K ⊆ S → r ∈ Ioc (0 : ℝ) 1 →
    (∀ y ∈ S, intrinsicEDist S x y < E r → y ∈ K ∧ r * gapBaseCurvature S y ≤ 1) →
    E (c * r ^ 2) ≤ (surfaceMeasure E3) {y ∈ S | intrinsicEDist S x y < E r} := by
  let ρ := tangentFraction 1
  let c := (surfaceMeasure Plane).real (ball 0 ρ)
  have hc : 0 < c := white_disk_area_pos (tangentFraction_pos zero_le_one)
  refine ⟨c,hc,?_⟩
  intro S K x r hs hx hk hks hr h
  obtain ⟨i,u,hdisk⟩ := exists_uniform_tangent_disk hs hx hk hks hr.1 hr.2 zero_le_one
    (fun y hy hy' => (h y hy hy').1) (fun y hy hy' => (h y hy hy').2)
  obtain ⟨_,_,_,_,_,_,_,P,hP,_,hproj,_⟩ := hdisk
  let U := {y ∈ S | intrinsicEDist S x y < E r}
  let Q := fun z => P z - P x
  have hQ : LipschitzWith 1 Q := lipschitz_tangent_projection hP x
  have hsub : ball (0 : Plane) (ρ * r) ⊆ Q '' U := by
    intro a ha
    obtain ⟨ha',he,_,_,hd⟩ := hproj a ha
    exact ⟨_,⟨ha',hd.trans_le (ENNReal.ofReal_le_ofReal
      (tangentFraction_small zero_le_one hr.1 hr.2).1)⟩,he⟩
  calc
    E (c * r ^ 2) ≤ surfaceMeasure Plane (ball 0 (ρ * r)) := by
      rw [tube_ball_dilation hr.1,ENNReal.ofReal_mul hc.le,mul_comm]
      exact mul_le_mul_right ENNReal.ofReal_toReal_le _
    _ ≤ surfaceMeasure E3 U := by
      rw [surfaceMeasure,surfaceMeasure,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
      refine mul_le_mul_right ((measure_mono hsub).trans ?_) _
      simpa only [ENNReal.coe_one,ENNReal.one_rpow,one_mul] using
        hQ.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) U

end RemovableSingularityLean.OneSidedCurvature
