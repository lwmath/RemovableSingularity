/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOAreaFrame
public import RemovableSingularityLean.LocalGeometry.JOBase
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Weighted tangential covectors for the second variation

§2. Use reciprocal coordinates to represent a covector
projected to the tangent plane. The derivative includes the normal
component of the changing reciprocal frame.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {X N : Plane → E3} {x : Plane} {w : Plane → ℝ} {B : Plane → E3 →L[ℝ] ℝ}
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

open ContinuousLinearMap

/-- Coordinate component of a tangent flux, weighted by area and a test. -/
@[expose] noncomputable def svWeight (X : Plane → E3) (w : Plane → ℝ)
    (B : Plane → E3 →L[ℝ] ℝ) (j : Fin 2) (x : Plane) : ℝ :=
  joArea X x * w x * B x (joDual X j x)

theorem sv_weight_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hw : ContDiffAt ℝ 1 w x) (hB : ContDiffAt ℝ 1 B x) (j : Fin 2) :
    ContDiffAt ℝ 1 (svWeight X w B j) x :=
  ((jo_area_smooth hc hi).mul hw).mul (hB.clm_apply ((jo_dual hc hi ht).1 j))

theorem sv_weight_deriv (hc : ContDiffAt ℝ 2 X x)
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hw : ContDiffAt ℝ 1 w x) (hB : ContDiffAt ℝ 1 B x) (i j : Fin 2) :
    D (svWeight X w B j) x (b i) =
      (ρ x * (∑ k, ⟪Y₀ k x, D (D X) x (b i) (b k)⟫) * w x + ρ x * D w x (b i)) * B x (Y₀ j x) +
      ρ x * w x * (D B x (b i) (Y₀ j x) -
        (∑ k, ⟪Y₀ j x, D (D X) x (b i) (b k)⟫ * B x (Y₀ k x)) -
        ⟪Y₀ j x, D N x (b i)⟫ * B x (N x)) := by
  obtain ⟨hY, hy, hd⟩ := jo_dual hc hi.self_of_nhds ht.self_of_nhds
  obtain ⟨_, hb, hρ⟩ := jo_area (Y := Y₀) hc hn ht.self_of_nhds hy hd
  have hb' := hb.differentiableAt one_ne_zero
  have hw' := hw.differentiableAt one_ne_zero
  have hB' := hB.differentiableAt one_ne_zero
  have hj := (hY j).differentiableAt one_ne_zero
  unfold svWeight
  rw [fderiv_fun_mul (hb'.fun_mul hw') (hB'.clm_apply hj), fderiv_fun_mul hb' hw',
    fderiv_clm_apply hB' hj]
  simp only [add_apply, smul_apply, smul_eq_mul, hρ, comp_apply, flip_apply,
    jo_dual_derivative hc hi hn ht hN, map_sub, map_neg, map_sum, map_smul]
  ring

end RemovableSingularityLean.LocalGeometry
