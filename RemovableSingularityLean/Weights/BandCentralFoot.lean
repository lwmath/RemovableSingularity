/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCentralLift
public import RemovableSingularityLean.Weights.BandNeighbors
public import RemovableSingularityLean.Weights.BandInitialSlope
public import RemovableSingularityLean.Weights.BandPathComparison
public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientFoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The normal foot remains in the range of the lift theorem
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

theorem band_central_foot (hs : embedded_surface S) (hp : proper_in S P₀)
    (hx : x ∈ S ∩ initialBand M (-1)) (hball : closedBall x s₀ ⊆ P₀)
    (hnear : ‖y-x‖ ≤ s₀ / 1048576) :
    ∃ z ∈ S ∩ initialBand M 0,
      ‖x‖ ≤ 2 * ‖z‖ ∧ relativeCurvatureRadius S x ≤ 4 * relativeCurvatureRadius S z ∧
      intrinsicEDist S z x < ENNReal.ofReal (cappedRadius S (‖z‖/100) z / 16384 / 2) ∧
      (z = y ∨ tubeNormalStep S ‖y-x‖ z y) ∧
      intrinsicEDist S x z ≤ ENNReal.ofReal (6 * ‖y-x‖) := by
  have hx' := hx.2.1
  have hr : 0 < s₀ := cappedRadius_pos hs (by positivity) hx.1
  have hc : s₀ ≤ ‖x‖/100 := cappedRadius_le_cap (by positivity) S x
  obtain ⟨z,hz,hzy,hzx,hd,hstep⟩ := tube_ambient_foot (y := y) hs hp hx.1
    (by positivity : 0 < ‖x‖/100) hball (by linarith only [hnear,hr])
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr (hp.1 hz).2
  have hdist : ‖x-z‖ ≤ 1/2 * ‖x‖ := by
    rw [norm_sub_rev]
    linarith only [hx',hzx,hnear,hc]
  have hlog := abs_le.mp (band_initial_log (M := M) hx' hz' (by norm_num) le_rfl hdist)
  have hr' := (initial_radius_lipschitz hp hx.1 hz).trans hd
  rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hr'
  have H := (abs_le.mp hr').2
  have hl : s₀ ≤ 2 * cappedRadius S (‖z‖/100) z := by linarith only [H,hnear,hr]
  refine ⟨z,⟨hz,hz',by linarith only [hlog.2,hx.2.2.1],
    by linarith only [hlog.1,hx.2.2.2]⟩,?_,band_path_comparison hx' hz' hdist hl,?_,?_,hd⟩
  · linarith only [norm_le_norm_sub_add x z,hdist]
  · rw [intrinsicEDist_comm]
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hr,hl])).mpr
      (by linarith only [hnear,hl,hr]))
  rcases hstep with h|⟨n,hn,t,ht,h⟩
  · exact Or.inl h
  exact Or.inr ⟨n,hn,t,⟨ht.1,ht.2.trans hzy⟩,h⟩


end RemovableSingularityLean.Weights
