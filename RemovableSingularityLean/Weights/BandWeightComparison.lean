/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathLip
public import RemovableSingularityLean.Weights.BandInteriorBall
public import RemovableSingularityLean.Weights.BandLogLip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing actual weights on the disjoint disks

§6. The sequence of local Lipschitz neighborhoods may
depend on the weight, but their common constant only uses the
weighted gradient bound and the central physical radius.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}
variable {z : E3}

theorem band_weight_comparison (hs : embedded_surface S) (hp : proper_in S P₀)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) (hθ : |θ| ≤ 1) (hB : 0 ≤ B)
    (hZ : ∀ x ∈ countDomain S M δ i, relativeCurvatureRadius S x * ‖bandZ S W θ x‖ ≤ B)
    (hx : x ∈ countInterior S M δ i) (hz : z ∈ S)
    (hd : intrinsicEDist S x z < E (cappedRadius S (‖x‖ / 100) x / 16384)) :
    W x ≤ exp ((B+1)/4096) * W z := by
  let r := cappedRadius S (‖x‖ / 100) x
  have hr₀ : 0 < ‖x‖ := hx.1.2.1
  have hr : 0 < r := cappedRadius_pos hs (by positivity) hx.1.1
  let K : ℝ≥0 := ⟨4*(B+1)/r,by positivity⟩
  have hK : 0 < (K : ℝ) := by change 0 < 4*(B+1)/r; positivity
  have hh : dist (log (W x)) (log (W z)) ≤ (K : ℝ) * (r/16384) := by
    refine band_path_lip (f := fun z => log (W z)) (by positivity) hd ?_
    intro y hy hy'
    obtain ⟨ha,hb⟩ := band_interior_ball hs hp hx hy hy'
    apply band_log_lip hs ha (hw y ha) hreg hθ (hZ y ha)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hb hK.le)
    change B + 1 < r / 2 * (4 * (B+1) / r)
    field_simp
    linarith
  have hv : (K : ℝ) * (r/16384) = (B+1)/4096 := by
    change 4*(B+1)/r * (r/16384) = _
    field_simp
    ring
  have hx' := hw x (band_interior_ball hs hp hx hx.1.1 (by
    rw [intrinsicEDist_self hx.1.1]; exact ENNReal.ofReal_pos.mpr (by change 0 < r/16384; positivity))).1
  have hz' := hw z (band_interior_ball hs hp hx hz hd).1
  rw [Real.dist_eq,hv] at hh
  have hle := exp_le_exp.mpr (sub_le_iff_le_add.mp (abs_le.mp hh).2)
  rwa [exp_add,exp_log hx',exp_log hz'] at hle

end RemovableSingularityLean.Weights
