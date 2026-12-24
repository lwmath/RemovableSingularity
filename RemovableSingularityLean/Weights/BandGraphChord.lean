/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphSegment
public import RemovableSingularityLean.Weights.BandGraphFoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intrinsic distance between two points of one graphical sheet
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

variable {c y w : E3} {C K b : ℝ}

theorem band_graph_chord (hb : 0 < b) (he : ‖e‖ = 1)
    (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w) (h : tubeWallUnit S c e b j u)
    {p q : Plane} (hp : p ∈ ball (0:Plane) 1) (hq : q ∈ ball (0:Plane) 1) :
    let g := fun z => c + b • (j z + u z • e)
    b * dist p q ≤ ‖g p - g q‖ ∧
      intrinsicEDist S (g p) (g q) ≤ ENNReal.ofReal (3 * ‖g p - g q‖) := by
  intro g
  let R := j.toContinuousLinearMap.adjoint
  have hr : ‖R‖ ≤ 1 := by
    unfold R
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact j.norm_toContinuousLinearMap_le
  have hpq : b * dist p q ≤ ‖g p - g q‖ := by
    have H : p-q = b⁻¹ • R (g p - g q) := by
      calc
        _ = bandGraphCoord j c b (g p) - bandGraphCoord j c b (g q) := by
          unfold g
          rw [band_graph_coord hb hj,band_graph_coord hb hj]
        _ = _ := by unfold bandGraphCoord;rw [← smul_sub,← map_sub,sub_sub_sub_cancel_right]
    rw [dist_eq_norm,H,norm_smul,Real.norm_of_nonneg (by positivity),mul_inv_cancel_left₀ hb.ne']
    exact (R.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)
  obtain ⟨X,h₀,h₁,hX,hD,hv⟩ := band_graph_segment he hb h le_rfl hp hq
  have hS : MapsTo X I S := by
    intro t ht
    obtain ⟨z,hz,hz'⟩ := hX ht
    rw [← hz']
    exact (h.2.2 z hz).1
  have H := band_path_distance hS hD (by positivity : 0 ≤ 3*b*dist p q) hv
  rw [h₀,h₁] at H
  refine ⟨hpq,H.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpq (by norm_num)


end RemovableSingularityLean.Weights
