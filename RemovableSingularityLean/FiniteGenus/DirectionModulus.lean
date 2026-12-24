/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionTranslate
public import RemovableSingularityLean.RemovalCriteria.WhiteDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Interior regularity uniform in the direction

§3. Apply the same linear interior estimate as in
the curvature decay proof to translated zero-boundary corrections.
The estimate is independent of the direction, scale and boundary label.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Metric Set RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "B" => ball (0 : E3) 1
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

@[expose] def directionModulus (F : E3 → E3 → ℝ) (C : ℝ) : Prop :=
  ∀ (n : E3) (i : Plane →ₗᵢ[ℝ] E3) (h t : ℝ) (u : Plane → ℝ),
    ‖n‖ = 1 → (∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) → 0 < h → h < 1 / 8 → |t| ≤ 1 →
    (∀ y ∈ ball (0 : Plane) 1, |u y - t| ≤ 1 / 4 ∧ ContDiffAt ℝ 2 u y ∧
      ‖fderiv ℝ u y‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 1 ∧
      (∑ j, ∑ k, comparisonA F h n i.toContinuousLinearMap y (u y) (gradient u y) j k *
        fderiv ℝ (fderiv ℝ u) y (e j) (e k)) =
          comparisonB F h n i.toContinuousLinearMap y (u y) (gradient u y)) →
    ∀ x : Plane, ‖x‖ < 1 / 2 → ∀ y : Plane, dist y x < 1 / 32 →
      ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * Real.sqrt (dist y x)

theorem direction_modulus {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 ≤ C ∧ directionModulus F C := by
  obtain ⟨C,hC,h⟩ := white_scalar_modulus hl hh hf hell (1 / 16) (by constructor <;> norm_num)
  rw [show (1 : ℝ) / 16 / 2 = 1 / 32 by norm_num] at h
  refine ⟨C,hC,?_⟩
  intro n i a t u hn hi ha ha' ht hu x hx y hy
  obtain ⟨hq,hess,hg⟩ := direction_translate (F := F) (i := i) hn hx ha ha' ht hu
  have hm := h _ _ hq ha (by linarith) n i _ hn hi hg (y - x)
    (mem_ball_zero_iff.mpr (by rwa [← dist_eq_norm]))
  simpa only [hess, add_sub_cancel, add_zero, ← dist_eq_norm] using hm

end RemovableSingularityLean.FiniteGenus
