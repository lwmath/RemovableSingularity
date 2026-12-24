/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEdgeRadial
public import RemovableSingularityLean.Weights.BandEdgeDifference
public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing transported logarithmic derivatives in the edge operator

§6. The actual fiber Hessian represents
the pairing in the edge average. Its radial kernel removes the
projection in the second slot after estimating the difference.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

theorem band_edge_projection (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν))
    (hh : ∀ (v : E3) (t : ℝ), F x (t • v) = |t| * F x v)
    (h₂ : ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,ν)‖ ≤ D)
    (hm : ∀ z ∈ s, 0 < m z) (hx : (0:ℝ) ∈ s) (hθ : 0 < θ) (ht : 0 < T)
    (hk : Continuous k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hD : 0 < D) (hA : 0 < A) (hd : 0 < d) (he : 0 < ε)
    (hy : ∀ y ∈ s, y ≠ 0 → d * ‖Y y‖ ≤ A)
    (hz : ∀ z ∈ s, d * ‖V z - svProj ν (Z z)‖ ≤ ε) :
    let Q := fun (_ : Bias) (_ y : ℝ) => (toDual ℝ E3).symm (joP F (x,ν) (Y y))
    |edgeAverage s m k θ T Q V 0 - edgeAverage s m k θ T Q Z 0| ≤ 2 * D * A * ε / d^2 := by
  intro Q
  have hb (y) (hys : y ∈ s) (hne : y ≠ 0) : ‖(toDual ℝ E3).symm (joP F (x,ν) (Y y))‖ ≤
      D * A / d := by
    rw [LinearIsometryEquiv.norm_map]
    have h := (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,ν)).le_of_opNorm_le h₂ (0,Y y)
    rw [show ‖((0:E3),Y y)‖ = ‖Y y‖ by simp [Prod.norm_def]] at h
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have hu := (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,ν) (0,Y y)).le_of_opNorm_le h (0,w)
    rw [show ‖((0:E3),w)‖ = ‖w‖ by simp [Prod.norm_def],
      ← chart_vertical_hessian (hg.of_le (by decide))] at hu
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    rw [le_div_iff₀ hd,mul_assoc,mul_comm _ d]
    exact mul_le_mul_of_nonneg_left (hy y hys hne) hD.le
  rw [← band_edge_radial hg hh s m k θ T Y Z]
  refine (band_edge_difference hm hx hθ ht hk hs hn hone
    (by positivity : 0 < D * A / d) (by positivity : 0 < ε / d) hb
    (fun z hz' => (le_div_iff₀' hd).mpr (hz z hz'))).trans_eq ?_
  ring

end RemovableSingularityLean.Weights
