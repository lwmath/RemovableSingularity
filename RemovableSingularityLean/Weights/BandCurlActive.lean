/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlMeeting
public import RemovableSingularityLean.Weights.BandActiveError
public import RemovableSingularityLean.Weights.BandEdgeDifference
public import RemovableSingularityLean.Weights.BandProjection
public import RemovableSingularityLean.Weights.BandHitBound
public import RemovableSingularityLean.Weights.BandLabelPairing
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interior part of the curl

§7. Only the tangential projection of each preceding field
is visible under rotation. This applies also to the partially
admitted mean in the mixed term.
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

private theorem band_curl_radial (n : E3)
    (s : Finset ℝ) (m k : ℝ → ℝ) (θ T : ℝ) (Y Z : ℝ → E3) :
    let Q := fun (_ : Bias) (_ y : ℝ) => -tubeCross n (Y y)
    edgeAverage s m k θ T Q (fun y => svProj n (Z y)) 0 = edgeAverage s m k θ T Q Z 0 := by
  intro Q
  have hmean (y : ℝ) (u : Bias) (q : ℝ) :
      entryMean s m (fun z => svProj n (Z z)) 0 y u q =
        svProj n (entryMean s m Z 0 y u q) := by
    simp only [entryMean, map_smul, map_add, map_sum]
  have hQ (u : Bias) (y : ℝ) (v : E3) : ⟪Q u 0 y, svProj n v⟫ = ⟪Q u 0 y, v⟫ := by
    change ⟪Q u 0 y, v - ⟪n, v⟫ • n⟫ = _
    have hz : ⟪Q u 0 y, n⟫ = 0 := (band_curl_pair n (Y y) n).symm.trans
      (band_curl_normal n (Y y))
    rw [inner_sub_right, real_inner_smul_right, hz, mul_zero, sub_zero]
  unfold edgeAverage
  refine integral_congr_ae (Eventually.of_forall fun u => Finset.sum_congr rfl fun y _ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [hmean, ← map_sub (svProj n), hQ u y]

theorem band_curl_project (hν : ‖ν‖ = 1)
    (hm : ∀ z ∈ s, 0 < m z) (hx : (0:ℝ) ∈ s) (hθ : 0 < θ) (ht : 0 < T)
    (hk : Continuous k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hA : 0 < A) (hd : 0 < d) (he : 0 < ε)
    (hy : ∀ y ∈ s, y ≠ 0 → d * ‖Y y‖ ≤ A)
    (hz : ∀ z ∈ s, d * ‖V z - svProj ν (Z z)‖ ≤ ε) :
    let Q := fun (_ : Bias) (_ y : ℝ) => -tubeCross ν (Y y)
    |edgeAverage s m k θ T Q V 0 - edgeAverage s m k θ T Q Z 0| ≤ 2 * A * ε / d^2 := by
  intro Q
  have hb (y) (hys : y ∈ s) (hne : y ≠ 0) : ‖-tubeCross ν (Y y)‖ ≤ A / d :=
    (band_curl_norm hν _).trans ((le_div_iff₀' hd).mpr (hy y hys hne))
  rw [← band_curl_radial ν s m k θ T Y Z]
  refine (band_edge_difference hm hx hθ ht hk hs hn hone
    (by positivity : 0 < A / d) (by positivity : 0 < ε / d) hb
    (fun z hz' => (le_div_iff₀' hd).mpr (hz z hz'))).trans_eq ?_
  ring

theorem band_curl_active (hS : embedded_surface S) (hx : 0 < ‖x‖)
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hd : 0 < d) (hA : 0 < A)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (ht : 0 < T) (he : 0 < ε) :
    let ν := gapBaseNormal S x x
    let m := fun b => bandMass W (p x) (n x) (a b x)
    let Y := fun b => bandRaise x (bandHeightForm p a x b)
    let V := fun b => bandRaise x (bandHitForm S W (bandHit p n a b) x) - θ • bandR S x
    let Z := fun y => bandZ S W θ (bandHit p n a y x)
    let Q := fun (_ : Bias) (_ y : ℝ) => -tubeCross ν (Y y)
    (∀ b ∈ s, b ≠ 0 → d * ‖Y b‖ ≤ A) →
    (∀ b ∈ s, d * ‖V b‖ ≤ B) →
    (∀ z ∈ s, d * ‖V z - svProj ν (Z z)‖ ≤ ε) →
    |(∫ u, bandLabelContraction s W p n a k θ T (bandCurlPair ν) x u ∂biasMeasure) +
      edgeAverage s m k θ T Q Z 0| ≤
      (∫ v, |deriv k v|) * (1*A*(B+A)/d^2) + 2 * A * ε / d^2 := by
  intro ν m Y V Z Q hY hV hz
  have h₀ := hf.2.2.2.2.2.2.2.1
  have hm (y) (hy : y ∈ s) : 0 < m y :=
    hw (bandHit p n a y x) (hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).2.2.2
  have hν : ‖ν‖ = 1 := norm_gapBaseNormal hS (hf.1 ▸ hf.2.2.1.self_of_nhds)
  have hi : Integrable k := hk.continuous.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc hs)
  have hl := band_label_contraction hf hw hreg hk hi θ ht (bandCurlPair ν)
  rw [integral_congr_ae (hl.mono fun _ h => h.2)]
  have heq : (fun (_ : Bias) (_ b : ℝ) => (toDual ℝ E3).symm (bandCurlPair ν (Y b))) = Q := by
    funext u z b
    exact (toDual ℝ E3).symm_apply_apply (-tubeCross ν (Y b))
  have ha := (band_active_error hS hx hf hw hreg hθ hθ' hd one_pos hA (band_curl_bound hν)
    hk hs hn ht hY hV).2
  rw [heq] at ha
  have hb := band_curl_project hν hm h₀ hθ ht hk.continuous hs hn hone hA hd he hY hz
  refine le_trans ?_ (add_le_add ha hb)
  exact (show ∀ a b c : ℝ, |a+c| ≤ |a+b|+|b-c| from fun a b c => by
    simpa only [add_sub_assoc,sub_sub_cancel] using abs_sub (a+b) (b-c)) _ _ _

end RemovableSingularityLean.Weights
