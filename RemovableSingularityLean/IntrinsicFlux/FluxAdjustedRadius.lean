/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCoreWeight
public import RemovableSingularityLean.IntrinsicFlux.FluxCoreBranch
public import RemovableSingularityLean.IntrinsicFlux.FluxRayRadius
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The adjusted radius on both sides of the core circle

§5. Use the intrinsic logarithmic factor
and the normalized core distance. Exterior points have a relative
neighborhood where the cutoff is one.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- The radius S of the paper, allowing a jump at an interface. -/
@[expose] noncomputable def fluxAdjustedRadius (F : E3 → E3 → ℝ) (S P : Set E3)
    (d k : ℝ) (y : E3) : ℝ :=
  let s := fluxRadius S P d k
  s y * Real.exp (fluxCoreWeight S P d k y * fluxIntrinsicRatio F S y (fluxDirection S s y))

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_adjusted_exterior (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x : E3} (hx : x ∈ fluxOmega S P d k) (F : E3 → E3 → ℝ) :
    let s := fluxRadius S P d k
    let Y := fun y => Real.log (fluxAdjustedRadius F S P d k y)
    let Z := fun y => Real.log (fluxOuterRadius F S s y)
    Y =ᶠ[𝓝[S] x] Z ∧ gapBaseGradient S Y x = gapBaseGradient S Z x := by
  intro s Y Z
  have he : Y =ᶠ[𝓝[S] x] Z := by
    filter_upwards [flux_core_weight_exterior hs hd hk hsel hx] with y hy
    simp only [Y,Z,fluxAdjustedRadius,fluxOuterRadius,hy,one_mul,s]
  refine ⟨he,?_⟩
  simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hx.1]

theorem flux_adjusted_log (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {x p : E3} (hx : x ∈ S) (hp : p ∈ P)
    (hdist : intrinsicEDist S p x ≤ E (k * cappedRadius S d p / 20))
    (F : E3 → E3 → ℝ) :
    let l := k * cappedRadius S d p / 20
    let s := fluxRadius S P d k
    let Y := fun y => Real.log (fluxAdjustedRadius F S P d k y)
    let Z := fun y => Real.log (fluxOuterRadius F S s y)
    ∀ᶠ y in 𝓝[S] x, Y y = Real.log (s y) +
      fluxRadiusCut ((s y - l)/l) * (Z y - Real.log (s y)) := by
  intro l s Y Z
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp).1)) (by norm_num)
  filter_upwards [flux_core_active hs hd hk hsel hx hp hdist,
    flux_core_weight_local hs hd hk hsel hx hp hdist] with y hy hw
  have h : s y = l + (intrinsicEDist S p y).toReal := hy.2.2
  have hn : s y ≠ 0 := by
    rw [h]
    exact (add_pos_of_pos_of_nonneg hl ENNReal.toReal_nonneg).ne'
  have he : fluxCoreWeight S P d k y = fluxRadiusCut ((s y - l)/l) := by
    rw [hw,h,add_sub_cancel_left]
  change Real.log (s y * Real.exp (fluxCoreWeight S P d k y * _)) =
    Real.log (s y) + _ * (Real.log (s y * Real.exp _) - Real.log (s y))
  rw [Real.log_mul hn (Real.exp_pos _).ne',Real.log_exp,Real.log_mul hn (Real.exp_pos _).ne',
    Real.log_exp,add_sub_cancel_left,he]
end RemovableSingularityLean.IntrinsicFlux
