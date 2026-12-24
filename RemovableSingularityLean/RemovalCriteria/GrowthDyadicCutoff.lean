/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthCutoff
public import RemovableSingularityLean.RemovalCriteria.GrowthCutoffUpper
public import RemovableSingularityLean.RemovalCriteria.GrowthCutoffCurvature
public import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusSum
public import RemovableSingularityLean.RemovalCriteria.GrowthHardy
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The annular cutoff inequality for growth

§3. Both the exponent threshold and the coefficient of
the inner annulus are chosen before the window and initial scale.
The remaining constant can depend on the fixed window.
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

local notation "E" => ENNReal.ofReal

theorem growth_dyadic_cutoff {C : ℝ} (hC : 0 < C) :
    ∃ s₀ B₀ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 < B₀ ∧
    ∀ {F :  E3 → E3 → ℝ} {S W : Set E3} {l : ℝ}, 0 < l →
    (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
    (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
    (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
    embedded_surface S → proper_in S P₀ → stationary F S P₀ →
    IsOpen W → W ⊆ P₀ → μ (S ∩ W) < ⊤ →
    (∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ x in S ∩ W, gapBaseCurvature S x ^ 2 * φ x ^ 2 ∂μ) ≤
        C * (∫ x in S ∩ W, ‖gapBaseGradient S φ x‖ ^ 2 + φ x ^ 2 ∂μ)) →
    ∀ j₀ : ℕ, closedBall (0 : E3) (2 * growthRadius j₀) \ {0} ⊆ W →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioc 0 s₀, ∀ᶠ j in atTop,
      let b := dyadicWeight (growthArea S) s
      E (s * ∑ i ∈ Finset.Ico j₀ j, b i) +
        (∫⁻ x in (S ∩ ball (0 : E3) (growthRadius j₀)) ∩ {x | growthRadius j < ‖x‖},
          E (‖x‖ ^ s * gapBaseCurvature S x ^ 2) ∂μ) ≤ E (K + B₀ * b j) := by
  obtain ⟨s₀,L,hs₀,hs₁,hL,h⟩ := growth_hardy hC
  obtain ⟨D,hD,hχ⟩ := growth_cutoff
  let A := D ^ 2 + 2 * D
  have hA : 0 < A := by unfold A; positivity
  refine ⟨s₀,L * A,hs₀,hs₁,mul_pos hL hA,?_⟩
  intro F S W l hl hb hh hf hS hp hstat ho hw hμ hstab j₀ hj₀
  let ρ := growthRadius j₀
  have hρ : 0 < ρ := Real.exp_pos _
  let M := S ∩ W
  let K := (1 + A / ρ ^ 2) * (surfaceMeasure E3).real M
  have hK : 0 ≤ K := mul_nonneg (by positivity) measureReal_nonneg
  have hw' : closedBall (0 : E3) ρ \ {0} ⊆ W := by
    refine Subset.trans ?_ hj₀
    exact sdiff_subset_sdiff_left (closedBall_subset_closedBall (by
      change ρ ≤ 2 * ρ
      linarith only [hρ]))
  refine ⟨L * K,mul_nonneg hL.le hK,?_⟩
  intro s hs
  filter_upwards [eventually_ge_atTop j₀] with j hj
  intro b
  have hr : growthRadius j ≤ ρ := growth_radius_anti hj
  have hsub : growthAnnulus j ⊆ W := by
    intro x hx
    refine hw' ⟨mem_closedBall_zero_iff.mpr (hx.2.trans hr),?_⟩
    exact show x ≠ 0 from norm_pos_iff.mp ((half_pos (Real.exp_pos _)).trans hx.1)
  obtain ⟨ζ,hζ,hk,ht,hz,h₁,hi,hm,hu⟩ := hχ hr
  have htw := ht.trans hj₀
  have hI := growth_integrable hS hp ho hw hμ hζ hk htw
  have hsum := growth_annulus_sum (measurableSet_gap_surface hS) hμ hw'
    (show s ≤ 2 by linarith only [hs.2,hs₁]) h₁ (hI (s - 2)).1
  have hcurv := growth_cutoff_curvature hw' h₁ (hI s).2.1
  have hupper := growth_cutoff_upper hS hp ho hw hμ hsub hD hρ hs.1.le hk htw hζ hz hi hm hu
  have H := (h hl hb hh hf hS hp hstat ho hw hμ hstab s hs ζ hζ hk htw).trans
    (mul_le_mul_of_nonneg_left hupper hL.le)
  refine (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum hs.1.le))
    hcurv).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hs.1.le (integral_nonneg fun x => by positivity))
    (integral_nonneg fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal (H.trans_eq (by rw [mul_add,← mul_assoc L A]))

end RemovableSingularityLean.RemovalCriteria
