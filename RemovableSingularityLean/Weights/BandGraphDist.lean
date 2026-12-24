/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphFoot
public import RemovableSingularityLean.Weights.BandPathProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint distance in graph coordinates and the central label
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

theorem band_graph_dist (hb : 0 < b) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hx : c + b • (j z + u z • e) = x)
    {ℓ : ℝ} (hd : ‖c - x‖ ≤ ℓ * (16384*b)) : dist (0:Plane) z ≤ 16384*ℓ := by
  let R := j.toContinuousLinearMap.adjoint
  have hr : ‖R‖ ≤ 1 := by
    unfold R
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact j.norm_toContinuousLinearMap_le
  have he : b⁻¹ • R (x-c) = z := by
    rw [← hx]
    exact band_graph_coord hb hj u c z
  rw [dist_zero_left,← he,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hb]
  refine ((R.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)).trans ?_
  rw [norm_sub_rev]
  exact hd.trans_eq (by ring)

theorem band_path_center {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}
    {s : Finset ℝ} {a : ℝ → E3 → ℝ} (hf : bandPathFrame S M δ i x p n s a) :
    fderiv ℝ (bandHit p (n ∘ p) (fun l => a l ∘ p) 0) x = svProj (gapBaseNormal S x x) := by
  obtain ⟨_,⟨_,_,_,_,hz⟩,_,hpx,hpc,hm,_,hdp⟩ := hf
  have ht : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hpc.continuousAt.tendsto,hm⟩
  refine (hdp.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [ht.eventually hz] with y hy
  simp only [bandHit,Function.comp_apply,bandPoint,hy.2.1,zero_mul,zero_smul,add_zero]


end RemovableSingularityLean.Weights
