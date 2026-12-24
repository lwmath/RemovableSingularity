/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedRadius
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local smoothness of the core weight across its boundary

§5. Outside the closed cores the weight is locally
constant. Near any point of a closed core the same smooth radius
branch gives the argument of the cutoff on both sides.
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

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_core_weight_smooth (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T) {x : E3} (hx : x ∈ S)
    {u : E3 → ℝ} (hu : ContDiffAt ℝ 2 u x) (he : fluxRadius S P d k =ᶠ[𝓝[S] x] u) :
    ∃ χ : E3 → ℝ, ContDiffAt ℝ 1 χ x ∧ fluxCoreWeight S P d k =ᶠ[𝓝[S] x] χ := by
  by_cases h : x ∈ fluxOmega S P d k
  · exact ⟨fun _ => 1,contDiffAt_const,flux_core_weight_exterior hs hd hk hsel h⟩
  have hn : ¬ ∀ p ∈ P, E (k * cappedRadius S d p / 20) < intrinsicEDist S p x :=
    fun hw => h ⟨hx,hw⟩
  push Not at hn
  obtain ⟨p,hp,hp'⟩ := hn
  let l := k * cappedRadius S d p / 20
  refine ⟨fun z => fluxRadiusCut ((u z-l)/l),?_,?_⟩
  · have hc : ContDiff ℝ 1 fluxRadiusCut := flux_radius_cut.1.of_le (by simp)
    have hu' : ContDiffAt ℝ 1 u x := hu.of_le (by decide)
    exact hc.contDiffAt.comp x ((hu'.sub contDiffAt_const).div_const l)
  filter_upwards [he,flux_core_weight_local hs hd hk hsel hx hp hp',
    flux_core_active hs hd hk hsel hx hp hp'] with y hy hweight hact
  have hu' : u y = l + (intrinsicEDist S p y).toReal := hy.symm.trans hact.2.2
  rw [hweight,hu',add_sub_cancel_left]
end RemovableSingularityLean.IntrinsicFlux
