/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellDefect
import RemovableSingularityLean.Weights.BandPullback
import RemovableSingularityLean.Weights.BandRetract
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# The derivative of the angular cutoff

§7. Pulling all four functions back by the same surface
retraction fixes the tangential derivative and the sign of the boundary term.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_moment_cell_derivative (hs : embedded_surface S)
    {x : E3} (hx : x ∈ S) (hx' : 0 < ‖x‖)
    {f u z : E3 → ℝ} (hf : DifferentiableWithinAt ℝ f S x)
    (hu : DifferentiableWithinAt ℝ u S x) (hz : DifferentiableWithinAt ℝ z S x)
    (Y : E3 → E3) (b : E3 → ℝ) :
    let a := bandMomentDefect S Y b (fun y => f y^2)
    let e := bandMomentDefect S Y b (fun y => f y^2 * (1 + z y))
    let g := bandMomentDefect S Y b (fun y => f y^2 * (1 + u y * z y))
    svAreaFactor * (g x - (a x + u x * (e x - a x))) =
      -(f x^2 * z x) * ⟪svAreaFactor • Y x,gapBaseGradient S u x⟫ := by
  obtain ⟨p,hpx,_,hm,_,hdp⟩ := band_retract hs hx hx'
  let c := fun t : ℝ => p (x + t • Y x)
  have hc : c 0 = x := by simp [c,hpx]
  have hd {w : E3 → ℝ} (h : DifferentiableWithinAt ℝ w S x) :
      HasDerivAt (fun t => w (c t)) ⟪Y x,gapBaseGradient S w x⟫ 0 := by
    have hh := band_pullback_proj hs hdp.differentiableAt hm (f := w)
      (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
    rw [hpx] at hh
    have hl : HasDerivAt (fun t : ℝ => x + t • Y x) (Y x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (Y x)).const_add x
    rw [real_inner_comm]
    exact hh.comp_hasDerivAt_of_eq _ hl (by simp)
  have ha := hd (w := fun y => f y^2) (hf.pow 2)
  have hu' := hd hu
  have hz' := hd hz
  have h₁ := hasDerivAt_const (0:ℝ) (1:ℝ)
  have he := (hd (w := fun y => f y^2 * (1 + z y)) ((hf.pow 2).mul ((differentiableWithinAt_const (c := (1:ℝ))).add hz))).unique
    (ha.mul (h₁.add hz'))
  have hg := (hd (w := fun y => f y^2 * (1 + u y * z y)) ((hf.pow 2).mul ((differentiableWithinAt_const (c := (1:ℝ))).add (hu.mul hz)))).unique
    (ha.mul (h₁.add (hu'.mul hz')))
  simp only [Pi.add_apply,Pi.mul_apply,hc] at he hg
  dsimp only [bandMomentDefect]
  rw [hg,he,real_inner_smul_left]
  ring

end RemovableSingularityLean.Weights
