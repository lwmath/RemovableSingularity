/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
public import RemovableSingularityLean.IntrinsicFlux.FluxScaleChange
public import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
import RemovableSingularityLean.OneSidedCurvature.PatchEquation
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A uniform upper bound for Gauss curvature on rescaled patches

§5. Fix the vertical Hessian and mixed trace
bounds for the original integrand. Translation and scaling evaluate the
Hessian within the same compact set and multiply the trace by the scale.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature RemovalCriteria FiniteGenus
open scoped RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "D" => fderiv ℝ

theorem flux_scaled_gauss {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {c : E3} {r : ℝ}, ‖c‖ + |r| / 2 ≤ 1 / 2 →
      ∀ {S : Set E3}, embedded_surface S → massStationary (fun y : E3 => F (c + r • y)) S →
      ∀ x ∈ S, x ∈ K → massGauss S x ≤ H := by
  obtain ⟨L,hL,hsize,_⟩ := white_coefficient_bounds hf
  have hL' := one_pos.trans_le hL
  have hk : K ⊆ U := closedBall_subset_ball (by norm_num)
  refine ⟨L ^ 2 / (2 * l ^ 2), by positivity, ?_⟩
  intro c r h S hs hstat x hx hxK
  let G := fun y : E3 => F (c + r • y)
  obtain ⟨hr,hk',_⟩ := flux_scale_patch h
  obtain ⟨hb',hh',hf',hell'⟩ := flux_scale_inputs hb hh hf hell h
  obtain ⟨n,φ,hφ⟩ := exists_normal_chart hs hx
  obtain ⟨ν,hν,hd,hu,ht⟩ := hφ.oriented_normal hs
  have hd' := hd.differentiableAt one_ne_zero
  have hy : c + r • x ∈ K := hk' hxK
  obtain ⟨hp,hm⟩ := hsize (c + r • x,n)
    ⟨hy,mem_closedBall_zero_iff.mpr (hφ.1.le.trans (by norm_num)),hφ.1.ge⟩
  have hP (v) (hv : ⟪n,v⟫ = 0) : l * ‖v‖ ^ 2 ≤ D (D (G x)) n v v ∧
      D (D (G x)) n v v ≤ L * ‖v‖ ^ 2 := by
    refine ⟨hell' x (hk hxK) n hφ.1 v hv, (le_abs_self _).trans ?_⟩
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact (D (D (G x)) n v).le_of_opNorm_le ((D (D (G x)) n).le_of_opNorm_le hp v) v
  have hH : |mixedNormalTrace G x n| ≤ L := by
    have hc := hf _ (hk hy) n (norm_ne_zero_iff.mp (hφ.1.trans_ne one_ne_zero))
    have he := (flux_scale_change hc (D φ 0 ∘ EuclideanSpace.basisFun (Fin 2) ℝ)).2.2
    change |joH G (x,n)| ≤ L
    rw [he, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hm
  obtain ⟨W,hW,hxW,hw⟩ := hstat x ⟨hx,hk hxK⟩
  obtain ⟨b,hb''⟩ := stationary_shape_bound_on hs hφ (hk hxK) hν hd' ht hl hb' hh'
    (fun y hy z hz => (hf' y hy z hz).of_le (by decide)) hP hW hw hxW hH
  rw [massGauss_eq_normalMatrix hs hφ hu.self_of_nhds hd' ht b]
  exact hb''.trans (sub_le_self _ (by positivity))

end RemovableSingularityLean.IntrinsicFlux
