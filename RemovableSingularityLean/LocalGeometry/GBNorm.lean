/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeakBounds
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summing the Sobolev and Hölder bounds

§2. Use ordered coordinate derivatives for the Sobolev sum
and operator norms for the C² terms. The diagonal contributes zero in
the Hölder quotient. The eight weak derivatives work for all tests.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem two_sum_bound {f : Fin 2 → ℝ} {M : ℝ} (hf : ∀ i, f i ≤ M) :
    ∑ i, f i ≤ 2*M := by
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (hf _) (hf _)

theorem graphbound_sum {C r p γ : ℝ} {u : Plane → ℝ} (hr : 0 < r)
    (hC : 0 ≤ C) (hγ : 0 < γ) (h :
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal p
      let U := fun x => u x - u 0
      (∀ x ∈ B, |U x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C) ∧
      (∀ x ∈ B, ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        C * dist x y ^ γ) ∧
      MemLp U q μ ∧ lpNorm U q μ ≤ C ∧
      ∀ i j k : Fin 2,
        let P := fun x => fderiv ℝ u x (e j)
        let H := fun x => fderiv ℝ (fderiv ℝ u) x (e i) (e j)
        MemLp P q μ ∧ lpNorm P q μ ≤ C ∧ MemLp H q μ ∧ lpNorm H q μ ≤ C ∧
        ∃ g : Plane → ℝ, MemLp g q μ ∧ lpNorm g q μ ≤ C ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          (∫ x in B, P x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (e j)) ∧
          (∫ x in B, H x * φ x) = -(∫ x in B, P x * fderiv ℝ φ x (e i)) ∧
          (∫ x in B, g x * φ x) = -(∫ x in B, H x * fderiv ℝ φ x (e k))) :
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal p
      let U := fun x => u x - u 0
      let P := fun j x => fderiv ℝ u x (e j)
      let H := fun i j x => fderiv ℝ (fderiv ℝ u) x (e i) (e j)
      let T := fderiv ℝ (fderiv ℝ u)
      ∃ g : Fin 2 → Fin 2 → Fin 2 → Plane → ℝ,
        MemLp U q μ ∧ (∀ i j k, MemLp (P j) q μ ∧ MemLp (H i j) q μ ∧ MemLp (g i j k) q μ) ∧
        (∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          ∀ i j k, (∫ x in B, P j x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (e j)) ∧
            (∫ x in B, H i j x * φ x) = -(∫ x in B, P j x * fderiv ℝ φ x (e i)) ∧
            (∫ x in B, g i j k x * φ x) = -(∫ x in B, H i j x * fderiv ℝ φ x (e k))) ∧
        (∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ 19*C * dist x y ^ γ) ∧
        lpNorm U q μ + (∑ j, lpNorm (P j) q μ) + (∑ i, ∑ j, lpNorm (H i j) q μ) +
          (∑ i, ∑ j, ∑ k, lpNorm (g i j k) q μ) +
          (⨆ x : B, |U x|) + (⨆ x : B, ‖fderiv ℝ u x‖) + (⨆ x : B, ‖T x‖) +
          (⨆ x : B, ⨆ y : B, ‖T x - T y‖ / dist (x : Plane) y ^ γ) ≤ 19*C := by
  obtain ⟨h0,hH,hU,hL,hparts⟩ := h
  intro B μ q U P H T
  choose g hM hbound htest using fun i j k => (hparts i j k).2.2.2.2
  refine ⟨g, hU, fun i j k => ⟨(hparts i j k).1, (hparts i j k).2.2.1,hM i j k⟩,
    fun φ hd hs ht i j k => htest i j k φ hd hs ht, ?_, ?_⟩
  · intro x hx y hy
    exact (hH x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  let : Nonempty B := ⟨⟨0,mem_ball_self hr⟩⟩
  have hP : (∑ j, lpNorm (P j) q μ) ≤ 2 * C := two_sum_bound fun j => (hparts 0 j 0).2.1
  have h2 : (∑ i, ∑ j, lpNorm (H i j) q μ) ≤ 2 * (2 * C) :=
    two_sum_bound fun i => two_sum_bound fun j => (hparts i j 0).2.2.2.1
  have h4 : (∑ i, ∑ j, ∑ k, lpNorm (g i j k) q μ) ≤ 2 * (2 * (2 * C)) :=
    two_sum_bound fun i => two_sum_bound fun j => two_sum_bound fun k => hbound i j k
  have h5 : (⨆ x : B, |U x|) ≤ C := ciSup_le fun x => (h0 x x.2).1
  have h6 : (⨆ x : B, ‖fderiv ℝ u x‖) ≤ C := ciSup_le fun x => (h0 x x.2).2.1
  have h7 : (⨆ x : B, ‖T x‖) ≤ C := ciSup_le fun x => (h0 x x.2).2.2
  have h8 : (⨆ x : B, ⨆ y : B, ‖T x - T y‖ / dist (x : Plane) y ^ γ) ≤ C := by
    refine ciSup_le fun x => ciSup_le fun y => ?_
    by_cases hxy : (x : Plane) = y
    · rw [hxy, dist_self, Real.zero_rpow hγ.ne', div_zero]
      exact hC
    have hpos := dist_pos.mpr hxy
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos γ)).mpr (hH x x.2 y y.2)
  exact (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add hL hP) h2) h4) h5) h6) h7) h8).trans_eq (by ring)

end RemovableSingularityLean.LocalGeometry
