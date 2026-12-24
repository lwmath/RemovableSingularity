/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometry
public import RemovableSingularityLean.LocalGeometry.LogGapNormal
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three Hessian blocks of the normal graph density

§2. The input estimates here concern the ambient integrand at
one area vector. All dependence on the curvature enters through the jet.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace

private theorem gap_block_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E →L[ℝ] E →L[ℝ] ℝ} {F : E →L[ℝ] ℝ} {L : ℝ} (hH : ‖H‖ ≤ L)
    (hF : ‖F‖ ≤ L) (u v w : E) :
    |H u v + F w| ≤ L * ‖u‖ * ‖v‖ + L * ‖w‖ := by
  refine (abs_add_le _ _).trans ?_
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact add_le_add ((H.le_opNorm₂ u v).trans (by gcongr))
    ((F.le_opNorm w).trans (by gcongr))

variable {T W : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {i : T →ₗᵢ[ℝ] W} {D : T →L[ℝ] T} {a b c ε m L : ℝ} {x n : W}
  {G : W × W → ℝ}

/-- From ambient estimates to the three required blocks. The lower bound
is used only on the tangent plane of the base. -/
theorem gap_block_bounds {p : ℝ × T}
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n, i v⟫ = 0)
    (hD : ‖D‖ ≤ a) (hc : |c| ≤ a ^ 2)
    (hz : 0 ≤ p.1) (hza : p.1 * a ≤ 1 / 2)
    (hZ : ‖(n, (b + 2 * p.1 * c) • n - i (D p.2))‖ ≤ 5 * (1 + a))
    (hm : 0 < m) (hL : 0 < L)
    (hG : ContDiffAt ℝ 2 G (gapJet x n i D b c p))
    (hF : ‖fderiv ℝ G (gapJet x n i D b c p)‖ ≤ 16 * L)
    (hH : ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) (gapJet x n i D b c p)) ≤ 16 * L)
    (hell : ∀ u : W, ⟪n, u⟫ = 0 → m / 2 * ‖u‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ G) (gapJet x n i D b c p) (0, u) (0, u)) :
    let H := fderiv ℝ (fderiv ℝ (G ∘ gapJet x n i D b c)) p
    (∀ v : T, m / 8 * ‖v‖ ^ 2 ≤ H (0, v) (0, v) ∧
      H (0, v) (0, v) ≤ 1024 * L * ‖v‖ ^ 2) ∧
    (∀ v : T, |H (1, 0) (0, v)| ≤ 1024 * L * (1 + a) * ‖v‖) ∧
    |H (1, 0) (1, 0)| ≤ 1024 * L * (1 + a ^ 2) := by
  have ha := (norm_nonneg _).trans hD
  have hJ := (contDiff_gapJet x n i D b c).contDiffAt (x := p)
  have he := fderiv_fderiv_comp_apply hG hJ
  have hξ (v : T) : ‖((0 : W), -i (v + p.1 • D v))‖ ≤ 2 * ‖v‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_neg, i.norm_map]
    exact (gap_cofactor_bounds hD hz hza v).2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [he, fderiv_gapJet_xi, fderiv_fderiv_gapJet_xi_xi, map_zero, add_zero]
    constructor
    · refine le_trans ?_ (hell _ (by rw [inner_neg_right, hi, neg_zero]))
      rw [norm_neg, i.norm_map]
      calc
        _ = m / 2 * (‖v‖ / 2) ^ 2 := by ring
        _ ≤ _ := by gcongr; exact (gap_cofactor_bounds hD hz hza v).1
    · refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      calc
        _ ≤ 16 * L * (2 * ‖v‖) * (2 * ‖v‖) := by gcongr <;> first | exact hH | exact hξ v
        _ = 64 * L * ‖v‖ ^ 2 := by ring
        _ ≤ _ := by gcongr; norm_num
  · intro v
    rw [he, fderiv_gapJet_z, fderiv_gapJet_xi, fderiv_fderiv_gapJet_z_xi]
    refine (gap_block_upper hH hF _ _ _).trans ?_
    have huv : ‖((0 : W), -i (D v))‖ ≤ a * ‖v‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_neg, i.norm_map]
      exact (D.le_opNorm v).trans (by gcongr)
    calc
      _ ≤ 16 * L * (5 * (1 + a)) * (2 * ‖v‖) + 16 * L * ((1 + a) * ‖v‖) := by
        have hle := huv.trans (mul_le_mul_of_nonneg_right
          (show a ≤ 1 + a by linarith) (norm_nonneg v))
        gcongr; exact hξ v
      _ = 176 * L * (1 + a) * ‖v‖ := by ring
      _ ≤ _ := by gcongr; norm_num
  · rw [he, fderiv_gapJet_z, fderiv_fderiv_gapJet_z_z]
    refine (gap_block_upper hH hF _ _ _).trans ?_
    have hzz : ‖((0 : W), (2 * c) • n)‖ ≤ 2 * (1 + a ^ 2) := by
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, hn,
        mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hc]
    calc
      _ ≤ 16 * L * (5 * (1 + a)) * (5 * (1 + a)) + 16 * L * (2 * (1 + a ^ 2)) := by
        gcongr
      _ = 16 * L * (25 * (1 + a) ^ 2 + 2 * (1 + a ^ 2)) := by ring
      _ ≤ 16 * L * (25 * (2 * (1 + a ^ 2)) + 2 * (1 + a ^ 2)) := by
        gcongr
        linarith only [sq_nonneg (a - 1)]
      _ = 832 * L * (1 + a ^ 2) := by ring
      _ ≤ _ := by gcongr; norm_num

end RemovableSingularityLean.LocalGeometry
