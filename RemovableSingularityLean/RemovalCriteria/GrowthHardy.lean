/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthAbsorb
public import RemovableSingularityLean.RemovalCriteria.GrowthStable
public import RemovableSingularityLean.RemovalCriteria.GrowthRadial
import Mathlib.Tactic.Positivity

/-!
# Weighted Hardy estimate with a uniform threshold

§3. The constants are chosen using only the stability
constant. The mixed integral remains on the right as s tends to zero.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

local notation "B" => ball (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)} : Set E3)

theorem growth_hardy {C : ℝ} (hC : 0 < C) :
    ∃ s₀ L : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 < L ∧
    ∀ {F : E3 → E3 → ℝ} {S W : Set E3} {l : ℝ}, 0 < l →
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    embedded_surface S → proper_in S P₀ → stationary F S P₀ →
    IsOpen W → W ⊆ P₀ → μ (S ∩ W) < ⊤ →
    (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in S ∩ W, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ W, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
    ∀ s ∈ Ioc 0 s₀, ∀ ζ : E3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ W →
    let M := S ∩ W
    s * (∫ x in M, ‖x‖ ^ (s - 2) * ζ x ^ 2 ∂μ) +
      (∫ x in M, ‖x‖ ^ s * gapBaseCurvature S x ^ 2 * ζ x ^ 2 ∂μ) ≤
    L * ((∫ x in M, ‖x‖ ^ s * ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ) +
      (∫ x in M, ‖x‖ ^ s * ζ x ^ 2 ∂μ) +
      (∫ x in M, ‖x‖ ^ (s - 1) * |ζ x| * ‖gapBaseGradient S ζ x‖ ∂μ)) := by
  obtain ⟨s₀,L,hs₀,hs₁,hL,h⟩ := growth_absorb hC
  refine ⟨s₀,L,hs₀,hs₁,hL,?_⟩
  intro F S W l hl hb hh hf hS hp hstat ho hw hμ hstab s hs ζ hζ hk ht M
  refine h s hs _ _ _ _ _ ?_ ?_ ?_ ?_
    (growth_radial hl hb hh hf hS hp hstat ho hw hμ (hs.2.trans hs₁.le) hζ hk ht)
    (growth_stable hC hS hp ho hw hμ hζ hk ht hstab s)
  all_goals exact integral_nonneg fun x => by positivity

end RemovableSingularityLean.RemovalCriteria
