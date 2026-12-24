/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTestSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Summing the signed Stokes identities

§5. Keep the sum of the boundary integrals signed.
Only the test derivative is charged cell by cell. Each orientation
has absolute value one, so there is no center count in the estimate.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

open scoped ENNReal
local notation "E" => ENNReal.ofReal

theorem flux_stokes_bound {Z : Set E3} (hZ : Z.Finite)
    {r v b ε : Z → ℝ} {w : Z → Q → ℝ} {J : Z → Set Q} {a I K : ℝ≥0∞}
    (hε : ∀ p, ε p = 1 ∨ ε p = -1)
    (he : ∀ p, r p = v p - ε p * (b p - ∫ q in J p, w p q))
    (hv : a * E |∑' p, v p| ≤ I)
    (hw : a * (∑' p, ∫⁻ q in J p, E |w p q|) ≤ K) :
    a * E |(∑' p, r p) + ∑' p, ε p * b p| ≤ I + K := by
  let _ := hZ.fintype
  let u := fun p => ε p * (∫ q in J p, w p q)
  have h : (∑' p, r p) + ∑' p, ε p * b p = (∑' p, v p) + ∑' p, u p := by
    simp only [tsum_fintype,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [he]
    unfold u
    ring
  have ht : E |∑' p, u p| ≤ ∑' p, ∫⁻ q in J p, E |w p q| := by
    rw [← Real.eNorm_eq_ofReal_abs]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun p => ?_)
    have h1 : |ε p| = 1 := by rcases hε p with hp | hp <;> simp [hp]
    unfold u
    rw [Real.eNorm_eq_ofReal_abs,abs_mul,h1,one_mul,← Real.eNorm_eq_ofReal_abs]
    simpa only [Real.eNorm_eq_ofReal_abs] using
      (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (J p)) (w p))
  rw [h,← Real.eNorm_eq_ofReal_abs]
  refine (mul_le_mul_right (eNorm_add_le _ _) _).trans ?_
  rw [mul_add,Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
  exact add_le_add hv ((mul_le_mul_right ht _).trans hw)


end RemovableSingularityLean.IntrinsicFlux
