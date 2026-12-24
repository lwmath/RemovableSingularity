/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentDisk
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.NormNum

/-!
# Comparing intrinsic and ambient distances on the tangent disk

§5. The two endpoints belong to the same chart.
Join their projections by a straight segment, then lift that segment
using the derivative bound on the disk.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature
open scoped NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem flux_weight_distance {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {R H : ℝ} (h : IsTangentGraphDisk S p i n u R H)
    {x y : E3} (hx : x ∈ S) (hy : y ∈ S)
    (hpx : intrinsicEDist S p x < ENNReal.ofReal R)
    (hpy : intrinsicEDist S p y < ENNReal.ofReal R) :
    intrinsicEDist S x y ≤ ENNReal.ofReal (2 * dist x y) := by
  obtain ⟨_, _, _, _, hu, _, _, P, hP, _, hmap, hinv⟩ := h
  let X := tangentGraph p i n u
  let B := ball (0 : Plane) R
  have hX (z) (hz : z ∈ B) : DifferentiableAt ℝ X z :=
    differentiableAt_tangentGraph p i n
      ((hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by decide))
  have hL : LipschitzOnWith 2 X B := by
    refine (convex_ball _ _).lipschitzOnWith_of_nnNorm_fderiv_le hX fun z hz => ?_
    have hb : ‖fderiv ℝ X z‖ ≤ 2 := (hmap z hz).2.2.1.trans (by norm_num)
    exact_mod_cast hb
  obtain ⟨ha, he⟩ := hinv x hx hpx
  obtain ⟨hb, hf⟩ := hinv y hy hpy
  let γ : ℝ → Plane := AffineMap.lineMap (P x - P p) (P y - P p)
  have hγ : MapsTo γ (Icc 0 1) B := (convex_ball _ _).mapsTo_lineMap ha hb
  have hlip : LipschitzWith (nndist (P x - P p) (P y - P p)) γ := lipschitzWith_lineMap _ _
  have hd := intrinsicEDist_le_of_lipschitzOnWith zero_le_one
    (show MapsTo (X ∘ γ) (Icc 0 1) S from fun _ ht => (hmap _ (hγ ht)).1)
    (hL.comp hlip.lipschitzOnWith hγ)
  simp only [Function.comp_apply, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    X, he, hf, NNReal.coe_mul, NNReal.coe_ofNat, coe_nndist, mul_one] at hd
  refine hd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  simpa only [NNReal.coe_one, one_mul] using (lipschitz_tangent_projection hP p).dist_le_mul x y

end RemovableSingularityLean.IntrinsicFlux
