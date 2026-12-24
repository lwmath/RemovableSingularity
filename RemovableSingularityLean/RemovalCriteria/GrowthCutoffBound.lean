/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GrowthCutoffCost
public import RemovableSingularityLean.RemovalCriteria.GrowthPower
public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pointwise cost of the dyadic test

§3. Only the transition at the shrinking scale bears a
dyadic weight. The cost outside it is fixed by the outer radius.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter InnerProductSpace
open scoped Topology

open Metric Set MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

open OneSidedCurvature

theorem growth_cutoff_bound {S : Set E3} {ζ : E3 → ℝ} {D ρ s : ℝ} {j : ℕ}
    (hS : embedded_surface S) (hD : 0 < D) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hζ : ContDiff ℝ 1 ζ) (hz : ∀ x, |ζ x| ≤ 1)
    (hi : ∀ x ∈ growthAnnulus j, ‖fderiv ℝ ζ x‖ ≤ D / growthRadius j)
    (hm : ∀ x ∉ growthAnnulus j, ‖x‖ ≤ ρ → fderiv ℝ ζ x = 0)
    (ho : ∀ x, ρ < ‖x‖ → ‖fderiv ℝ ζ x‖ ≤ D / (2 * ρ))
    {x : E3} (hx : x ∈ S) (hx' : ‖x‖ ≤ 1) :
    let A := D ^ 2 + 2 * D
    let V := ‖gapBaseGradient S ζ x‖
    ‖x‖ ^ s * V ^ 2 + ‖x‖ ^ s * ζ x ^ 2 + ‖x‖ ^ (s - 1) * |ζ x| * V ≤
      (1 + A / ρ ^ 2) + (growthAnnulus j).indicator
        (fun _ => A * growthRadius j ^ (s - 2)) x := by
  intro A V
  have hV : V ≤ ‖fderiv ℝ ζ x‖ := by
    obtain ⟨f,hf⟩ := hS x hx
    have hn := (gap_local_normal_eventually hf).self_of_nhds.2.1
    unfold V
    rw [higher_gradient_local hS hx hf (hζ.differentiable one_ne_zero x)]
    exact (tube_proj_le hn (gradient ζ x)).trans_eq ((toDual ℝ E3).symm.norm_map _)
  have hv : 0 ≤ V := norm_nonneg _
  have hz' : ‖x‖ ^ s * ζ x ^ 2 ≤ 1 := by
    refine (mul_le_of_le_one_left (sq_nonneg _) (Real.rpow_le_one (norm_nonneg _) hx' hs)).trans ?_
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hz x) 2
  have hA : 0 ≤ A / ρ ^ 2 := by unfold A; positivity
  by_cases hj : x ∈ growthAnnulus j
  · rw [indicator_of_mem hj]
    have h := growth_cutoff_cost (show 0 < growthRadius j from Real.exp_pos _)
      hj.1.le hj.2 hD.le hv (hV.trans (hi x hj)) (hz x) hs
    unfold A at *
    linarith only [hz',hA,h]
  rw [indicator_of_notMem hj,add_zero]
  rcases le_or_gt ‖x‖ ρ with h | h
  · rw [hm x hj h,norm_zero] at hV
    rw [le_antisymm hV hv]
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_add,add_zero]
    exact hz'.trans (le_add_of_nonneg_right hA)
  have h' := growth_outer_cost hρ h hx' hD.le hv (hV.trans (ho x h)) (hz x) hs
  unfold A
  linarith only [hz',h']

end RemovableSingularityLean.RemovalCriteria
