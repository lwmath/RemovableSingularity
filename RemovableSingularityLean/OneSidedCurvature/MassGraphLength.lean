/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith

/-!
# Intrinsic distance on the scaled graph

§4. Lift the radial segment of the planar disk to a path in the
surface. The slope bound controls its length after rescaling by the
reciprocal of the curvature at the center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric
open scoped NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem mass_graph_length {S : Set E3} {p n : E3} {Q s : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} (hq : 0 < Q) (hs : s ≤ 1 / 24) (hn : ‖n‖ = 1) (h0 : u 0 = 0)
    (hg : ∀ y ∈ ball 0 s, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧
      p + Q⁻¹ • (i y + u y • n) ∈ S) :
    ∀ y ∈ ball 0 s, ‖i y + u y • n‖ ≤ 1 ∧
      intrinsicEDist S p (p + Q⁻¹ • (i y + u y • n)) ≤ ENNReal.ofReal (1 / (8 * Q)) := by
  let F := fun x => i x + u x • n
  have hF (x) (hx : x ∈ ball (0 : Plane) s) (z) (hz : z ∈ ball (0 : Plane) s) :
      ‖F x - F z‖ ≤ 3 * ‖x - z‖ := by
    have h := (convex_ball (0 : Plane) s).norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (hg a ha).1.differentiableAt (by norm_num)) (fun a ha => (hg a ha).2.1)
      hz hx
    dsimp only [F]
    rw [add_sub_add_comm, ← map_sub, ← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [i.norm_map, norm_smul, hn, mul_one]
    linarith only [h]
  have hF₀ : F 0 = 0 := by simp [F, h0]
  intro y hy
  have hy' := mem_ball_zero_iff.mp hy
  have hz : (0 : Plane) ∈ ball 0 s := mem_ball_self ((norm_nonneg y).trans_lt hy')
  constructor
  · have h := hF y hy 0 hz
    rw [hF₀, sub_zero, sub_zero] at h
    exact h.trans (by linarith only [hy', hs])
  let φ := fun x => p + Q⁻¹ • F x
  have hφ₀ : φ 0 = p := by simp [φ, hF₀]
  let L : ℝ≥0 := ⟨Q⁻¹ * 3, mul_nonneg (inv_nonneg.mpr hq.le) (by norm_num)⟩
  have hφ : LipschitzOnWith L φ (ball 0 s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz'
    change dist (p + Q⁻¹ • F x) (p + Q⁻¹ • F z) ≤ Q⁻¹ * 3 * dist x z
    rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le), dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF x hx z hz') (inv_nonneg.mpr hq.le)
  let γ : ℝ → Plane := AffineMap.lineMap 0 y
  have hγ : MapsTo γ (Icc 0 1) (ball 0 s) := (convex_ball _ _).mapsTo_lineMap hz hy
  have hlip : LipschitzWith (nndist 0 y) γ := lipschitzWith_lineMap _ _
  have hd := intrinsicEDist_le_of_lipschitzOnWith zero_le_one
    (show MapsTo (φ ∘ γ) (Icc 0 1) S from fun _ ht => (hg _ (hγ ht)).2.2)
    (hφ.comp hlip.lipschitzOnWith hγ)
  simp only [Function.comp_apply, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    hφ₀, NNReal.coe_mul, coe_nndist, dist_zero_left, mul_one] at hd
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  change Q⁻¹ * 3 * ‖y‖ ≤ 1 / (8 * Q)
  rw [mul_assoc, one_div, mul_inv, mul_comm (8 : ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_left (by linarith only [hy', hs]) (inv_nonneg.mpr hq.le)

end RemovableSingularityLean.OneSidedCurvature
