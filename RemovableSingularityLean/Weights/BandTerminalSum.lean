/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTerminalAtom
public import RemovableSingularityLean.Weights.BandTerminalBound
public import RemovableSingularityLean.OrderedLine.PerturbScaling
import Mathlib.Tactic.Positivity

/-!
# The terminal error is supported on the exceptional set

§6. Sum the absolute values over all
terminal labels. The terminal drop bound counts both members of
an exchange at the cutoff without a multiplicity factor.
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

theorem band_terminal_sum (hS : embedded_surface S)
    (hx : x ∈ countDomain S M δ (i+1)) (hf : bandFrame S M δ i x p n s a)
    (hD : 0 ≤ D) (hP : ∀ v w, |P v w| ≤ D * ‖v‖ * ‖w‖)
    (hY : ∀ z ∈ s, z ≠ 0 →
      relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x z)‖ ≤ A)
    (hA : 0 ≤ A) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hJ : 1 ≤ J) (θ : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ v, scaledKernel k (δ (i+1)*M) J v ≤ C / J) :
    let L := δ (i+1)*M
    let T := bandLength L
    let g := scaledKernel k L J
    let d := relativeCurvatureRadius S x
    let Y := fun z => bandRaise x (bandHeightForm p a x z)
    let m := fun z => bandMass W (p x) (n x) (a z x)
    (∀ y ∈ terminalAtoms s 0 T, ∀ u : Bias, entryTime 0 y u = T →
      let V := fun u => entryDrop s m g θ T 0 y u • Y y
      let du := bandRaise x (fderiv ℝ (bandTerminalBias a T y) x)
      bandTerminalBias a T y x = (u : ℝ) ∧
        ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
          -2 * P (l-r) du = bandTerminalTerm P Y a x s m g θ T y) ∧
    (∑ y ∈ terminalAtoms s 0 T, |bandTerminalTerm P Y a x s m g θ T y|) ≤
      (bandExceptional S W θ L J).indicator (fun _ => (2 * D * A * (A+1) / d^2) * (6 * C)) x := by
  intro L T g d Y m
  have ht : 0 < T := exp_pos _
  have hJ' := zero_lt_one.trans_le hJ
  have hc : Continuous g := continuous_scaledKernel hk L J
  have hsup := scaledKernel_support hs hJ' L
  have hi : Integrable g := hc.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact isCompact_Icc hsup)
  have h0 := hf.2.2.2.2.2.2.2.1
  have hm (z) (hz : z ∈ s) : 0 < m z :=
    hw (bandHit p n a z x) (hf.2.2.2.2.2.2.2.2.2.2.2.1 z hz).2.2.2
  refine ⟨fun _ hy _ hu => band_terminal_term hf hm hc hi θ Y P hy hu,?_⟩
  by_cases he : x ∈ bandExceptional S W θ L J
  · rw [indicator_of_mem he]
    have hsum := sum_terminalDrop_le hm h0 hc hi θ ht hJ hC (fun _ hv => hsup hv) hbound
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum
      (show 0 ≤ (2 * D * A * (A+1) / d^2) by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => band_terminal_bound hS hx hf hD hP hY hy
      (band_terminal_nonneg hm h0 hc hi (scaledKernel_nonneg hn hJ' L) θ hy)
  rw [indicator_of_notMem he]
  refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
  have hz : terminalDrop s m g θ T 0 y = 0 := band_terminal_atom hf hs hJ' hw he y hy
  simp [bandTerminalTerm,hz]

end RemovableSingularityLean.Weights
