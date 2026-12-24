/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMeetingTotal
public import RemovableSingularityLean.Weights.BandSwitchBias
public import RemovableSingularityLean.Weights.BandRaise
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Vanishing of the exchange term for the curl

§7. Sum the actual traces over labels, before separating k
and its derivative. Both the vector jump and the differential of
the meeting parameter are parallel to the same difference.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {y b c : ℝ} {C : ℝ}
variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}
open InnerProductSpace Matrix
variable {F : E3 → E3 → ℝ} {ν : E3} {V Z : ℝ → E3} {ε B : ℝ}

/-- The rotated pairing used by the second version of the mixed term. -/
@[expose] noncomputable def bandCurlPair (ν : E3) : Bilin :=
  (toDual ℝ E3).toContinuousLinearMap.comp (-tubeCrossL ν)

theorem band_curl_pair (ν v w : E3) : bandCurlPair ν v w = ⟪-tubeCross ν v,w⟫ := by
  change (toDual ℝ E3) (-tubeCross ν v) w = _
  rfl

theorem band_curl_self (ν v : E3) : bandCurlPair ν v v = 0 := by
  rw [band_curl_pair,inner_neg_left,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact neg_eq_zero.mpr (dot_cross_self _ _)

theorem band_curl_normal (ν v : E3) : bandCurlPair ν v ν = 0 := by
  rw [band_curl_pair,inner_neg_left,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact neg_eq_zero.mpr (dot_self_cross _ _)

theorem band_curl_norm (hν : ‖ν‖ = 1) (v : E3) : ‖-tubeCross ν v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_neg,tubeCross_norm_sq,hν,one_pow,one_mul]
  exact sub_le_self _ (sq_nonneg _)

theorem band_curl_bound (hν : ‖ν‖ = 1) (v w : E3) :
    |bandCurlPair ν v w| ≤ 1 * ‖v‖ * ‖w‖ := by
  rw [band_curl_pair,one_mul]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (band_curl_norm hν v) (norm_nonneg _))

theorem band_curl_meeting (hx : 0 < ‖x‖) (hf : bandFrame S M δ i x p n s a)
    (ht : 0 < T) (m k : ℝ → ℝ) (θ : ℝ) (ν : E3) :
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    (∑ y ∈ s with y ≠ 0, -bandCurlPair ν (Y y)
      (bandRaise x (bandMeetingTrace s a m k θ T y x))) = 0 := by
  intro Y
  rw [band_meeting_total hf ht m k θ (bandCurlPair ν) Y]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [(band_switch_bias hx hf hb).fderiv,map_smul,map_smul,smul_apply,smul_eq_mul,
    map_smul,smul_eq_mul,map_sub (bandRaise x)]
  change -2 * (_ * (_ * bandCurlPair ν (Y b.1-Y b.2) (Y b.2-Y b.1))) = _
  rw [← neg_sub (Y b.1),map_neg,band_curl_self,neg_zero,mul_zero,mul_zero,mul_zero]

end RemovableSingularityLean.Weights
