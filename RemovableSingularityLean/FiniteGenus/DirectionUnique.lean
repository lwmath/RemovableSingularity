/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonOperator
import RemovableSingularityLean.RemovalCriteria.ComparisonPositive
import RemovableSingularityLean.FiniteGenus.DirectionPeak
import RemovableSingularityLean.FiniteGenus.DirectionContact
import RemovableSingularityLean.FiniteGenus.DirectionTrace
import RemovableSingularityLean.FiniteGenus.DirectionDifference
import RemovableSingularityLean.FiniteGenus.DirectionBalance
import Mathlib.Tactic.Positivity

/-!
# Uniqueness for the small stationary disks

§3. Choose a scale and Hessian tolerance before choosing the
normal and the frame. The quotient maximum gives a strictly negative
elliptic trace. Comparing the equations contradicts this sign with
the same two small parameters in every frame.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Set RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "K" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : E3) 1

theorem direction_unique {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) :
    ∃ δ > 0, δ ≤ (1 : ℝ) / 8 ∧
      ∀ (n : E3) (i : Plane →ₗᵢ[ℝ] E3) (h : ℝ), ‖n‖ = 1 → (∀ y, ⟪n, i y⟫ = 0) →
      |h| ≤ δ →
      let L := i.toContinuousLinearMap
      let solves := fun u : Plane → ℝ => ContinuousOn u K ∧
        ∀ y : Plane, ‖y‖ < 1 → ContDiffAt ℝ 2 u y ∧ |u y| ≤ 2 ∧ ‖gradient u y‖ ≤ 1 ∧
          ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ δ ∧
          (∑ j, ∑ k, comparisonA F h n L y (u y) (gradient u y) j k *
            fderiv ℝ (fderiv ℝ u) y (e j) (e k)) =
            comparisonB F h n L y (u y) (gradient u y)
      ∀ u v : Plane → ℝ, solves u → solves v → (∀ y, ‖y‖ = 1 → u y = v y) → EqOn u v K := by
  obtain ⟨C, hC, hc⟩ := direction_difference hF
  let δ := min (1 / 8) (l / 48 / 2 / C)
  have hδ : δ ≤ 1 / 8 := min_le_left _ _
  have hδ' : δ * C ≤ l / 48 / 2 := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨δ, by unfold δ; positivity, hδ, ?_⟩
  intro n i h hn ho hs L solves
  have hs' := hs.trans hδ
  have hle (u v : Plane → ℝ) (hu : solves u) (hv : solves v)
      (hb : ∀ y, ‖y‖ = 1 → u y = v y) (x : Plane) (hx : x ∈ K) : u x ≤ v x := by
    by_contra! hlt
    obtain ⟨y, m, hy, hm, hy', hmax⟩ :=
      direction_peak hu.1 hv.1 hb (mem_closedBall_zero_iff.mp hx) hlt
    obtain ⟨hcu, hu₀, hu₁, _, hue⟩ := hu.2 y hy
    obtain ⟨hcv, hv₀, hv₁, hv₂, hve⟩ := hv.2 y hy
    obtain ⟨hgrad, hess⟩ := direction_contact hy.le hm hcu hcv hmax
    obtain ⟨ha, hf⟩ := hc n i h hn ho hs' y _ _ _ _ m hy.le hu₀ hv₀ hu₁ hv₁ hy' hgrad
    obtain ⟨hsym, hpos⟩ := comparison_positive hn ho hy.le hu₁ hu₀ hs' hl hh hF hell
    refine direction_balance (D := fderiv ℝ (fderiv ℝ u) y) (by positivity) hC hm
      hδ' hs hv₂ ha ?_ (direction_trace (by positivity) hm hsym hpos hess)
    rw [hue, hve]
    exact hf
  intro u v hu hv hb x hx
  exact le_antisymm (hle u v hu hv hb x hx) (hle v u hv hu (fun y hy => (hb y hy).symm) x hx)

end RemovableSingularityLean.FiniteGenus
