/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius
public import RemovableSingularityLean.FiniteGenus.NormalCharts
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith

/-!
# Short segments in a normal chart

§6. The derivative at the origin is isometric, so one
can take a Lipschitz bound of 3/2 on a smaller chart. Every line
segment in that chart gives an intrinsic distance bound.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature FiniteGenus
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem initial_lift {S : Set E3} {x n : E3} {φ : Plane → E3}
    (h : normal_chart S x n φ) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ ball (0:Plane) r, ∀ v ∈ ball (0:Plane) r,
      intrinsicEDist S (φ u) (φ v) ≤ E (3 / 2 * dist u v) := by
  obtain ⟨_,_,hc,hm,_,⟨i,hi,_⟩,_⟩ := h
  have hn : ‖fderiv ℝ φ 0‖₊ < (3/2 : ℝ≥0) := by
    have hu : ‖fderiv ℝ φ 0‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by rw [hi,i.norm_map,one_mul]
    exact_mod_cast (show ‖fderiv ℝ φ 0‖ < (3:ℝ)/2 by linarith only [hu])
  obtain ⟨U,hU,hL⟩ := (hc.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).exists_lipschitzOnWith_of_nnNorm_lt _ hn
  have hN : U ∩ φ ⁻¹' S ∈ 𝓝 (0 : Plane) := inter_mem hU hm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨r,hr,?_⟩
  intro u hu v hv
  let γ : ℝ → Plane := AffineMap.lineMap u v
  have hγ : MapsTo γ (Icc 0 1) (U ∩ φ ⁻¹' S) :=
    ((convex_ball _ _).mapsTo_lineMap hu hv).mono_right hball
  have hlip : LipschitzWith (nndist u v) γ := lipschitzWith_lineMap _ _
  have hd := intrinsicEDist_le_of_lipschitzOnWith zero_le_one
    (show MapsTo (φ ∘ γ) (Icc 0 1) S from fun _ ht => (hγ ht).2)
    (hL.comp hlip.lipschitzOnWith fun _ ht => (hγ ht).1)
  simpa only [Function.comp_apply, γ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    NNReal.coe_mul, coe_nndist, mul_one,NNReal.coe_div,NNReal.coe_ofNat] using hd

end RemovableSingularityLean.Weights
