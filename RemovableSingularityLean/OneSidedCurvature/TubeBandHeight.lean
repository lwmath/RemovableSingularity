/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Height above the first sheet from the physical separation

§6. A slope bound of one costs a factor
of two in comparing vertical separation with ambient distance.
The relaxed cutoff at λ/100 then converts p to p/λ.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_band_height {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {s : ℝ} {e : E3} {u : Plane → ℝ}
    (he : ‖e‖ = 1) (hu : ∀ z ∈ ball p s, ContDiffAt ℝ 2 u z)
    (hd : ∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ 1)
    {R σ ρ ξ a b J C : ℝ} (hR : 0 < R) (hξ : 0 < ξ)
    (hσ : Real.exp (-a * J) / 100 ≤ σ / R) (hρ : ξ * σ ≤ ρ)
    {c x y : E3} :
    let P := i.toContinuousLinearMap.adjoint
    let h := fun z => ⟪e,z⟫ - u (P z)
    P x ∈ ball p s → P y ∈ ball p s → h y = 0 →
    dist (c + ρ • x) (c + ρ • y) ≤
      C * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    h x ≤ 200 * |C| / ξ * Real.exp (-(b - a) * J / 2) := by
  intro P h hx hy hz hdist
  have hp : dist (P x) (P y) ≤ dist x y := by
    simpa only [NNReal.coe_one,one_mul] using (white_projection_lipschitz i).dist_le_mul x y
  have hdif := (convex_ball p s).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hu z hz).differentiableAt (by decide)) hd hy hx
  rw [Real.norm_eq_abs,one_mul,← dist_eq_norm] at hdif
  have hinner := abs_real_inner_le_norm e (x - y)
  rw [inner_sub_right, he, one_mul, ← dist_eq_norm] at hinner
  have hheight : h x ≤ 2 * dist x y := by
    unfold h at hz ⊢
    linarith only [hz,(abs_le.mp hinner).2,(abs_le.mp (hdif.trans hp)).1]
  have hbase := (mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).mp hσ) hξ.le).trans hρ
  have hr : 0 < ρ := lt_of_lt_of_le (by positivity) hbase
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    ← dist_eq_norm] at hdist
  have heq : Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) =
      Real.exp (-a * J) * Real.exp (-(b - a) * J / 2) := by
    rw [← Real.exp_add,Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_add]
    congr 1
    ring
  rw [heq] at hdist
  apply hheight.trans
  apply le_of_mul_le_mul_left _ (show 0 < ξ * (Real.exp (-a * J) / 100 * R) by positivity)
  calc
    _ ≤ ρ * (2 * dist x y) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = 2 * (ρ * dist x y) := by ring
    _ ≤ 2 * (|C| * (Real.exp (-a * J) * Real.exp (-(b - a) * J / 2)) * R) := by
      exact mul_le_mul_of_nonneg_left (hdist.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) hR.le)) (by norm_num)
    _ = _ := by field_simp; ring

end RemovableSingularityLean.OneSidedCurvature
