/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLJetElliptic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of the graph flux

§4. The area vectors along the segment have axial
component one and norm at most three. Apply the real mean value
theorem to the flux evaluated on the fixed horizontal displacement.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric AffineMap LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_monotone {G : E3 → ℝ} {l : ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {p q : Plane} (hl : 0 < l) (hh : ∀ z (t : ℝ), G (t • z) = |t| * G z)
    (hc : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 G z)
    (ht : ∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) z v v)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,i w⟫ = 0) (hp : ‖p‖ ≤ 2) (hq : ‖q‖ ≤ 2) :
    l / 3 ^ 3 * ‖p - q‖ ^ 2 ≤
      (fderiv ℝ G (n - i p) - fderiv ℝ G (n - i q)) (-(i (p - q))) := by
  let w := -(i (p - q))
  let N : ℝ → E3 := lineMap (n - i q) (n - i p)
  have hw : (n - i p) - (n - i q) = w := by
    rw [sub_sub_sub_cancel_left, show w = -(i (p - q)) from rfl, map_sub, neg_sub]
  have horth : ⟪n,w⟫ = 0 := by rw [show w = -(i (p - q)) from rfl, inner_neg_right, hi, neg_zero]
  have hax (t : ℝ) : ⟪n,N t⟫ = 1 := by
    unfold N
    rw [lineMap_apply_module', hw, inner_add_right, real_inner_smul_right, horth,
      inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, mul_zero, zero_add, sub_zero]
  have hN (t : ℝ) : HasDerivAt N w t := by
    rw [← hw]
    exact hasDerivAt_lineMap
  let g := fun t => fderiv ℝ G (N t) w
  let d := fun t => fderiv ℝ (fderiv ℝ G) (N t) w w
  have hd (t : ℝ) : HasDerivAt g (d t) t := by
    have hne : N t ≠ 0 := fun h => zero_ne_one (by simpa only [h, inner_zero_right] using hax t)
    have hdiff := ((hc _ hne).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    simpa only [Function.comp_apply, map_zero, add_zero, g, d] using
      (hdiff.hasFDerivAt.comp_hasDerivAt t (hN t)).clm_apply (hasDerivAt_const _ w)
  obtain ⟨t, hmem, heq⟩ := exists_hasDerivAt_eq_slope g d (zero_lt_one : (0 : ℝ) < 1)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have hb (a : Plane) (ha : ‖a‖ ≤ 2) : n - i a ∈ closedBall (0 : E3) 3 := by
    rw [mem_closedBall, dist_zero_right]
    refine (norm_sub_le _ _).trans ?_
    rw [hn, i.norm_map]
    linarith only [ha]
  have hnorm : ‖N t‖ ≤ 3 := by
    rw [← dist_zero_right, ← mem_closedBall]
    exact (convex_closedBall (0 : E3) 3).lineMap_mem (hb q hq) (hb p hp) (Ioo_subset_Icc_self hmem)
  have h := slope_graph_elliptic hl hh hc ht hn hnorm (hax t) horth
  have hw' : ‖w‖ = ‖p - q‖ := (norm_neg _).trans (i.norm_map _)
  rw [hw'] at h
  refine h.trans_eq ?_
  simpa only [sub_zero, div_one, g, N, lineMap_apply_one, lineMap_apply_zero, sub_apply] using heq

end RemovableSingularityLean.OneSidedCurvature
