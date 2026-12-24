/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallPlateau
public import RemovableSingularityLean.OneSidedCurvature.TubeWallTruncateJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-sided divergence bound for the truncated wall flux

§4. Completing the square controls the term with the
second derivative of the concave truncation independently of its level.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem tube_wall_truncate_bounds {l K u v q s r D p B : ℝ} (hl : 0 < l) (hK : 0 < K)
    (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) (hs : 0 ≤ s) (hr : r ≤ 0)
    (ht : u * s ≤ v) (hc : -(u ^ 2) * r ≤ 6 * v)
    (hB : B ≤ K * (u + q)) (hp : l * q ^ 2 ≤ p + K * u * q) (hD : D ≤ K * (u + q)) :
    let K' := K + 3 * K ^ 2 / (2 * l)
    s * B ≤ K' * (v + s * q) ∧
      l * (s * q) ^ 2 ≤ s * (s * p) + K' * v * (s * q) ∧
      s * D + r * p ≤ K' * (v + s * q) := by
  intro K'
  have hneg : -(K ^ 2 / (4 * l)) * u ^ 2 ≤ p := by
    field_simp
    linarith only [sq_nonneg (2 * l * q - K * u),mul_le_mul_of_nonneg_left hp hl.le]
  have hadd : r * p ≤ 3 * K ^ 2 / (2 * l) * v := by
    refine (mul_le_mul_of_nonpos_left hneg hr).trans ?_
    calc
      _ = K ^ 2 / (4 * l) * (-(u ^ 2) * r) := by ring
      _ ≤ K ^ 2 / (4 * l) * (6 * v) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hn : s * (K * (u + q)) ≤ K * (v + s * q) := by
    linarith only [mul_le_mul_of_nonneg_left ht hK.le]
  have hK' : K ≤ K' := le_add_of_nonneg_right (by positivity)
  refine ⟨(mul_le_mul_of_nonneg_left hB hs).trans (hn.trans
    (mul_le_mul_of_nonneg_right hK' (by positivity))),?_,?_⟩
  · have hm := mul_le_mul hK' ht (mul_nonneg hu.le hs) (hK.le.trans hK')
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg s),
      mul_le_mul_of_nonneg_right hm (mul_nonneg hs hq)]
  unfold K'
  linarith only [(mul_le_mul_of_nonneg_left hD hs).trans hn,hadd,
    show 0 ≤ 3 * K ^ 2 / (2 * l) * (s * q) by positivity]

theorem tube_wall_truncate {l K a : ℝ} (hl : 0 < l) (hK : 0 < K) (ha : 0 < a)
    {g : Plane → ℝ} {X : Plane → Plane →L[ℝ] ℝ} {y : Plane}
    (h : 0 < g y ∧
      ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
      ‖X y‖ ≤ K * (|g y| + ‖gradient g y‖) ∧
      l * ‖gradient g y‖ ^ 2 ≤ X y (gradient g y) + K * |g y| * ‖gradient g y‖ ∧
      |wallDiv X y| ≤ K * (|g y| + ‖gradient g y‖)) :
    let v := tubeWallPlateau a ∘ g
    let Y := fun z => deriv (tubeWallPlateau a) (g z) • X z
    let K' := K + 3 * K ^ 2 / (2 * l)
    0 < v y ∧ ContDiffAt ℝ 1 v y ∧ ContDiffAt ℝ 1 Y y ∧
      ‖Y y‖ ≤ K' * (|v y| + ‖gradient v y‖) ∧
      l * ‖gradient v y‖ ^ 2 ≤ Y y (gradient v y) + K' * |v y| * ‖gradient v y‖ ∧
      wallDiv Y y ≤ K' * (|v y| + ‖gradient v y‖) := by
  intro v Y K'
  obtain ⟨hu,hg,hX,hB,hp,hD⟩ := h
  obtain ⟨hv,_,ht,hs,hr,hc⟩ := tube_wall_plateau_bounds ha hu
  obtain ⟨hvc,hY,hgrad,hdiv⟩ := tube_wall_truncate_jet (tube_wall_plateau_c2 ha) hg hX
  refine ⟨hv,hvc,hY,?_⟩
  rw [abs_of_pos hu] at hB hp hD
  rw [abs_of_pos (show 0 < v y from hv),hgrad,hdiv]
  simp only [Y,norm_smul,Real.norm_of_nonneg hs,smul_apply,map_smul,smul_eq_mul]
  exact tube_wall_truncate_bounds hl hK hu hv (norm_nonneg _) hs hr ht hc hB hp
    ((le_abs_self _).trans hD)

end RemovableSingularityLean.OneSidedCurvature
