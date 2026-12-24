/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.MovingNormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

/-!
# Squared radius in a normal chart

§2. The chart has normal acceleration at the center, so the
coordinate Hessian computes the surface Hessian there. Using the
local normal derivative makes the sign of the curvature term explicit.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff


open FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

private theorem slot_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : Plane → V} (hc : ContDiffAt ℝ 2 φ 0) (v w : Plane) :
    D (fun y => D φ y w) 0 v = D (D φ) 0 v w := by
  have hh := (hc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hd := hh.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w (0 : Plane))
  rw [hd.fderiv]
  simp

/-- Surface Hessian of the squared distance to the origin, with
shape equal to the differential of the oriented unit normal. -/
theorem jo_radial_hessian {S : Set E3} {x n : E3} {φ ν : Plane → E3}
    (h : normal_chart S x n φ) (h0 : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 (0 : Plane), ∀ v, ⟪ν y,D φ y v⟫ = 0)
    (v w : Plane) :
    D (D (fun y => ‖φ y‖ ^ 2)) 0 v w =
      2 * ⟪v,w⟫ - 2 * ⟪x,n⟫ * ⟪D ν 0 v,D φ 0 w⟫ := by
  have hA := h.shape_identity h0 hd ht v w
  obtain ⟨_, hx, hc, _, _, ⟨i, hi, _⟩, _⟩ := h
  have hs : ContDiffAt ℝ 2 (fun y => ‖φ y‖ ^ 2) 0 := hc.norm_sq ℝ
  have he : (fun y => D (fun z => ‖φ z‖ ^ 2) y w) =ᶠ[𝓝 (0 : Plane)]
      (2 : ℝ) • (fun y => ⟪φ y,D φ y w⟫) := by
    filter_upwards [hc.eventually (by simp)] with y hy
    rw [(hy.differentiableAt (by decide)).hasFDerivAt.norm_sq.fderiv]
    simp [two_smul, two_mul]
  have h1 := (hc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have h2 := h1.clm_apply (differentiableAt_const w)
  rw [← slot_derivative hs, he.fderiv_eq, fderiv_const_smul_field,
    Pi.smul_apply, smul_apply, smul_eq_mul,
    fderiv_inner_apply ℝ (hc.differentiableAt (by decide)) h2, slot_derivative hc,
    hA, hx, real_inner_smul_right]
  have hmetric : ⟪D φ 0 v,D φ 0 w⟫ = ⟪v,w⟫ := by
    rw [hi v, hi w, i.inner_map_map]
  rw [hmetric]
  ring

end RemovableSingularityLean.LocalGeometry
