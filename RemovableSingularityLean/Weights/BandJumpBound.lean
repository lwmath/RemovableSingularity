/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBiasDerivative
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounds for the boundary terms at fixed entry times

§6. The central atom contributes positive mass before every
noncentral entry. Each jump is therefore nonnegative, so the boundary
sum satisfies the weighted Cauchy–Schwarz inequality.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset MeasureTheory

variable {s : Finset ℝ} {i : ℝ} {r m k : ℝ → ℝ} {θ T : ℝ}
  (hk : Continuous k) (hint : Integrable k) (hn : ∀ v, 0 ≤ k v)
  (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (hr : r i = 0)
  (hp : ∀ y ∈ s, y ≠ i → 0 < r y)

include hk hint hn hm hi hr hp

theorem band_jump_nonneg {y : ℝ} (hy : y ∈ s) (hne : y ≠ i) :
    0 ≤ bandJump k θ (∑ z ∈ s with r z < r y, m z) (m y) (r y) := by
  have ht := hp y hy hne
  have hσ : 0 < ∑ z ∈ s with r z < r y, m z :=
    sum_pos (fun z hz => hm z (mem_filter.mp hz).1)
      ⟨i,mem_filter.mpr ⟨hi,hr.trans_lt ht⟩⟩
  rw [band_jump_integral hk hint hσ (hm y hy).le ht θ]
  exact setIntegral_nonneg measurableSet_Ioc fun q hq =>
    div_nonneg (hn _) (add_pos hσ hq.1).le

theorem band_boundary_nonneg :
    0 ≤ bandBoundary k θ s i r m T (fun _ => (1 : ℝ)) := by
  simp only [bandBoundary, smul_eq_mul, mul_one]
  refine sum_nonneg fun y hy => ?_
  obtain ⟨hy',hne,_⟩ := mem_filter.mp hy
  exact band_jump_nonneg hk hint hn hm hi hr hp hy' hne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem band_boundary_triangle (D : ℝ → E) :
    ‖bandBoundary k θ s i r m T D‖ ≤ bandBoundary k θ s i r m T (fun y => ‖D y‖) := by
  unfold bandBoundary
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun y hy => ?_)
  obtain ⟨hy',hne,_⟩ := mem_filter.mp hy
  rw [norm_smul,Real.norm_of_nonneg (band_jump_nonneg hk hint hn hm hi hr hp hy' hne),
    smul_eq_mul]

theorem band_boundary_sq (D : ℝ → E) :
    ‖bandBoundary k θ s i r m T D‖ ^ 2 ≤
      bandBoundary k θ s i r m T (fun _ => (1 : ℝ)) *
        bandBoundary k θ s i r m T (fun y => ‖D y‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (band_boundary_triangle hk hint hn hm hi hr hp D) 2).trans ?_
  simp only [bandBoundary, smul_eq_mul, mul_one]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy',hne,_⟩ := mem_filter.mp hy
    exact band_jump_nonneg hk hint hn hm hi hr hp hy' hne
  · intro y hy
    obtain ⟨hy',hne,_⟩ := mem_filter.mp hy
    exact mul_nonneg (band_jump_nonneg hk hint hn hm hi hr hp hy' hne) (sq_nonneg _)
  · intro y _
    rw [mul_pow, sq, mul_assoc]

theorem band_boundary_norm {D : ℝ → E} {C : ℝ} (hD : ∀ y ∈ s, y ≠ i → ‖D y‖ ≤ C) :
    ‖bandBoundary k θ s i r m T D‖ ≤ bandBoundary k θ s i r m T (fun _ => (1 : ℝ)) * C := by
  refine (band_boundary_triangle hk hint hn hm hi hr hp D).trans ?_
  simp only [bandBoundary, smul_eq_mul, mul_one, sum_mul]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hy',hne,_⟩ := mem_filter.mp hy
  exact mul_le_mul_of_nonneg_left (hD y hy' hne)
    (band_jump_nonneg hk hint hn hm hi hr hp hy' hne)

end RemovableSingularityLean.Weights
