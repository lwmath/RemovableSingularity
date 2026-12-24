/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphAxis
public import RemovableSingularityLean.Weights.BandPathWindow
public import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A common normal for the path, including the single-sheet case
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

theorem band_path_axis (hs : embedded_surface S) (hp : proper_in S P₀)
    (hx : x ∈ S) (hr : 0 < ‖x‖) (hball : closedBall x (‖x‖ / 20) ⊆ P₀) :
    ∃ n : E3 → E3, ∀ y : E3, intrinsicEDist S x y <
        ENNReal.ofReal (cappedRadius S (‖x‖ / 100) x / 16384 / 2) →
      ContDiffAt ℝ 1 n y ∧
        ∀ᶠ z in 𝓝[S] y, gapBaseNormal S z z = n z ∨ gapBaseNormal S z z = -n z := by
  let r := cappedRadius S (‖x‖ / 100) x
  have hr' : 0 < ‖x‖ / 100 := by positivity
  have h₀ : 0 < r := cappedRadius_pos hs hr' hx
  have hc : r ≤ ‖x‖/100 := cappedRadius_le_cap hr'.le _ _
  obtain ⟨e,j,u,he,hj,hu,hu₀⟩ := tube_ambient_disk hs hp hx hr'
    ((closedBall_subset_closedBall (by linarith only [hc,hr])).trans hball)
  let q := bandGraphCoord j x (r / 2048)
  refine ⟨fun y => NormedSpace.normalize (e - j (gradient u (q y))),?_⟩
  intro y hy
  have hb : 0 < r / 2048 := by positivity
  have hxy : intrinsicEDist S (x + (r/2048) • (j 0 + u 0 • e)) y <
      ENNReal.ofReal (r/2048 * (1/2)) := by
    simp only [map_zero,hu₀,zero_smul,add_zero,smul_zero]
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by change r/16384/2 ≤ _; linarith only [h₀]))
  obtain ⟨w,hw,hg⟩ := tube_band_core hb (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num) he hj hu y hxy
  obtain ⟨_,_,hn,hN⟩ := band_graph_axis hs hb he hj hu hw hg
  refine ⟨hn,hN.mono ?_⟩
  intro z hz
  exact hz.2.2.imp Eq.symm fun h => neg_eq_iff_eq_neg.mp h.symm


end RemovableSingularityLean.Weights
