/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthDyadicCutoff
public import RemovableSingularityLean.RemovalCriteria.GrowthCutoffLimit
import Mathlib.Tactic.Linarith

/-!
# Growth dichotomy in a finite punctured neighborhood

§3. Choose the gap using the stability
constant alone. The fixed outer scale is then chosen inside the
neighborhood where the tests are valid.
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

theorem growth_in_window {C : ℝ} (hC : 0 < C) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧
    ∀ {F :  E3 → E3 → ℝ} {S W : Set E3} {l : ℝ}, 0 < l →
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    embedded_surface S → proper_in S P₀ → stationary F S P₀ →
    IsOpen W → W ⊆ P₀ → μ (S ∩ W) < ⊤ →
    (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in S ∩ W, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ W, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
    ∀ {σ K R : ℝ}, 1 < σ → σ < 2 →
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ((surfaceMeasure E3).restrict S) (ball 0 r \ {0}) < ⊤ ∧
      ((surfaceMeasure E3).restrict S).real (ball 0 r \ {0}) ≤ K * r ^ σ) →
    0 < R → ball (0 : E3) R \ {0} ⊆ W →
    let a := growthArea S
    limsup (dyadicRate a) atTop < 1 ∧
    ((limsup (dyadicRate a) atTop = 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ IntegrableOn (fun x => gapBaseCurvature S x ^ 2)
        (S ∩ ball (0 : E3) ρ) μ) ∨ s₀ < liminf (dyadicRate a) atTop) := by
  obtain ⟨s₀,B₀,hs₀,hs₁,hB,h⟩ := growth_dyadic_cutoff hC
  refine ⟨s₀,hs₀,hs₁,?_⟩
  intro F S W l hl hb hh hf hS hp hstat ho hw hμ hstab σ K R hσ hσ₂ harea hR hsub a
  obtain ⟨j₀,hj₀⟩ := ((tendsto_nhdsWithin_iff.mp growth_radius_zero).1.eventually_lt_const
    (half_pos hR)).exists
  have hw' : closedBall (0 : E3) (2 * growthRadius j₀) \ {0} ⊆ W :=
    (sdiff_subset_sdiff_left (closedBall_subset_ball (by linarith only [hj₀]))).trans hsub
  obtain ⟨K',hK',hcut⟩ := h hl hb hh hf hS hp hstat ho hw hμ hstab j₀ hw'
  obtain ⟨hu,hg⟩ := growth_cutoff_limit hS hp hσ hσ₂ harea hs₀ hK' hB hcut
  exact ⟨hu,hg.imp_left fun hz => ⟨hz.1,growthRadius j₀,Real.exp_pos _,hz.2⟩⟩

end RemovableSingularityLean.RemovalCriteria
