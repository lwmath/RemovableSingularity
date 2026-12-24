/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonSchauder
import RemovableSingularityLean.RemovalCriteria.ComparisonControl
import RemovableSingularityLean.RemovalCriteria.ComparisonPositive
import RemovableSingularityLean.RemovalCriteria.ComparisonSlope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The classical comparison equation on the open disk

§3. Freeze the coefficients along the actual strong solution.
The forcing is uniformly small in the half-Hölder norm because its
entire mixed trace has a factor h. Apply SCH-D2 at the angular exponent
one quarter, with all constants fixed before the frame and height.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : E3) 1
local notation "L" => Lp ℝ 4 diskVolume
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem comparison_classical (hsch : diskSchauder) {F : E3 → E3 → ℝ} {l d : ℝ}
    (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) (hd : 0 < d) :
    ∃ ε > 0, ε ≤ (1 : ℝ) / 4 ∧ ∃ ρ > 0, ρ ≤ (1 : ℝ) / 8 ∧
      ∀ (n : E3) (i : Plane →ₗᵢ[ℝ] E3) (h t : ℝ) (a : Circle → ℝ),
        ‖n‖ = 1 → (∀ y, ⟪n, i y⟫ = 0) → |h| ≤ ρ → |t| ≤ 1 →
        Continuous a → diskAngular a ε →
        ∀ (u : C(K, ℝ)) (g : C(K, Plane)) (W : Fin 2 → Fin 2 → L),
          diskStrong F h n i.toContinuousLinearMap u g W →
          (∀ w, u (diskRim w) = a w + t) → (∀ y : K, |u y - t| ≤ ε) →
          ‖g‖ ≤ 1 → (∀ y z : K, ‖g y - g z‖ ≤ 2 * Real.sqrt (dist y z)) →
          ∀ y ∈ ball (0 : Plane) 1,
            let I := i.toContinuousLinearMap
            let v := diskValue u
            let p := gradient v y
            ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ d ∧
            (∑ j, ∑ k, comparisonA F h n I y (v y) p j k *
              fderiv ℝ (fderiv ℝ v) y (e₂ j) (e₂ k)) = comparisonB F h n I y (v y) p := by
  obtain ⟨M, hM, hc⟩ := comparison_control hF
  have hm : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨C, hC, hreg⟩ := hsch (l / 48) M (by positivity) hm
  let ε := min (1 / 4) (d / C)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 / 4 := min_le_left _ _
  have hed : C * ε ≤ d := (le_div_iff₀' hC).mp (min_le_right _ _)
  refine ⟨ε, he, he', min (1 / 8) (ε / M), by positivity, min_le_left _ _, ?_⟩
  intro n i h t a hn ho hs ht ha ha' u g W hj hb hu hg hmod
  obtain ⟨hs₀, hs₁⟩ := le_min_iff.mp hs
  have hsmall : |h| * M ≤ ε := (le_div_iff₀ hm).mp hs₁
  have hu' (y : K) : |u y| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (u y) t
    linarith [hu y]
  have hg' (y : K) : ‖g y‖ ≤ 1 := (g.norm_coe_le_norm y).trans hg
  have hL (y z : K) : |u y - u z| ≤ dist y z :=
    (hj.1.slope y z).trans (mul_le_of_le_one_left dist_nonneg hg)
  obtain ⟨hA, hA', hf, hf'⟩ := hc n i h hn ho hs₀ u g hu' hg' hL hmod
  have heq (y : K) := comparison_positive hn ho
    (mem_closedBall_zero_iff.mp y.property) (hg' y) (hu' y) hs₀ hl hh hF hell
  let A := fun y : K => comparisonA F h n i.toContinuousLinearMap y.val (u y) (g y)
  let f := fun y : K => comparisonB F h n i.toContinuousLinearMap y.val (u y) (g y)
  have hsol := hreg ε he A f (fun y => (heq y).1) (fun y => (heq y).2) hA hA'
    (fun y => (hf y).trans hsmall) (fun y z => (hf' y z).trans
      (mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _))) a t u g W ha ha' hb hu hj.1 hj.2
  intro y hy I v p
  let x : K := ⟨y, ball_subset_closedBall hy⟩
  have hx : ‖x.val‖ < 1 := mem_ball_zero_iff.mp hy
  obtain ⟨hcu, hess, heq'⟩ := hsol x hx
  obtain ⟨hp, hnorm⟩ := hj.1.gradient x hx
  have hx' : v y = u x := by simp [v, diskValue, ball_subset_closedBall hy, x]
  refine ⟨hcu, hnorm.trans_le (hg' x), hess.trans hed, ?_⟩
  rw [hx', show p = g x from hp]
  exact heq'

end RemovableSingularityLean.RemovalCriteria
