/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathMassBound
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Change in the raised mass differential at two endpoints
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

local notation "Op" => E3 →L[ℝ] E3

theorem band_mass_adjoint {f : E3 → E3} (hy : 0 < ‖f x‖) :
    bandRaise x (bandHitForm S W f x) =
    (‖x‖ / ‖f x‖) • (fderiv ℝ f x).adjoint (bandZ S W 0 (f x)) := by
  let v := gapBaseGradient S (fun z => log (W z)) (f x)
  let Q := fderiv ℝ f x
  have he : bandHitForm S W f x = innerSL ℝ (Q.adjoint v) := by
    ext w
    exact (ContinuousLinearMap.adjoint_inner_left Q w v).symm
  have hZ : bandZ S W 0 (f x) = ‖f x‖ • v := by rw [bandZ,zero_smul,sub_zero]
  rw [he,band_raise_inner,hZ,map_smul,smul_smul,div_mul_cancel₀ _ hy.ne']

theorem band_adjoint_change {P Q : Op} {u v : E3} {b c : ℝ} :
    ‖b • P.adjoint u - c • Q.adjoint v‖ ≤
      |b-c| * (‖P‖ * ‖u‖) + |c| * (‖P-Q‖ * ‖u‖ + ‖Q‖ * ‖u-v‖) := by
  have he : b • P.adjoint u - c • Q.adjoint v =
      (b-c) • P.adjoint u + c • ((P-Q).adjoint u + Q.adjoint (u-v)) := by
    rw [map_sub,sub_apply,map_sub]
    module
  have hb (A : Op) (w : E3) : ‖A.adjoint w‖ ≤ ‖A‖ * ‖w‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using A.adjoint.le_opNorm w
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hb _ _) (hb _ _))) (abs_nonneg _)


end RemovableSingularityLean.Weights
