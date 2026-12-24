/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSwitchIdentity
public import RemovableSingularityLean.Weights.BandSwitchSum
public import RemovableSingularityLean.Weights.BandEntryDrop
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Positivity

/-!
# Exchange contributions for the actual boundary average

§6. Use the same heights, labels,
masses and scaled kernel as the derivative of the count. The
identity concerns the two exchanging labels, before summation
of the moving boundary terms in the divergence.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

local notation "Bilin" => E3 →L[ℝ] E3 →L[ℝ] ℝ
variable {s : Finset ℝ} {m k : ℝ → ℝ} {L J θ T d A D : ℝ}
variable {P : Bilin} {Y : ℝ → E3} {b : ℝ × ℝ}

variable {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {x : E3}
  {p n : E3 → E3} {a : ℝ → E3 → ℝ} {W : E3 → ℝ}

theorem band_frame_switch (hS : embedded_surface S)
    (hD : 0 ≤ D) (hP : ∀ v, 0 ≤ P v v ∧ P v v ≤ D * ‖v‖ ^ 2)
    (hx : x ∈ countDomain S M δ (i+1))
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hy : ∀ y ∈ s, y ≠ 0 →
      relativeCurvatureRadius S x * ‖bandRaise x (bandHeightForm p a x y)‖ ≤ A)
    (hθ : 0 < θ) (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hJ : 0 < J) :
    let d := relativeCurvatureRadius S x
    let L := δ (i+1)*M
    let T := bandLength L
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let g := scaledKernel k L J
    let U := fun b => bandSwitchFactor P Y b * switchRectangle s m g θ b
    let R := fun b => bandSwitchFactor P Y b * switchRectangle s m (deriv g) θ b
    (∀ u : Bias, bandA g θ s 0 (fun y => a y x) m T Y u =
      ∑ y ∈ s with y ≠ 0, entryDrop s m g θ T 0 y u • Y y) ∧
    (∀ b ∈ switchPairs s 0 T,
      let V := fun u => entryDrop s m g θ T 0 b.1 u • Y b.1 +
        entryDrop s m g θ T 0 b.2 u • Y b.2
      let du := bandRaise x (fderiv ℝ (fun z => (0 - a b.2 z) / (a b.1 z - a b.2 z)) x)
      ∃ u : Bias, (u : ℝ) = (0 - b.2) / (b.1 - b.2) ∧
        ∃ l r : E3, Tendsto V (𝓝[<] u) (𝓝 l) ∧ Tendsto V (𝓝[>] u) (𝓝 r) ∧
          -2 * P (l-r) du = U b + R b) ∧
    (∀ b ∈ switchPairs s 0 T, 0 ≤ U b) ∧
      (∑ b ∈ switchPairs s 0 T, U b) ≤ 4 * D * A^2 / d^2 ∧
      (∑ b ∈ switchPairs s 0 T, |R b|) ≤ 4 * D * A^2 / d^2 * ((∫ v, |deriv k v|) / J) := by
  intro d L T Y m g U R
  have hc : ContDiff ℝ 1 g := contDiff_scaledKernel hk L J
  have hsup : HasCompactSupport g := .of_support_subset_isCompact isCompact_Icc
    (scaledKernel_support hs hJ L)
  have hi : Integrable g := hc.continuous.integrable_of_hasCompactSupport hsup
  have hi' : Integrable (deriv g) :=
    (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsup.deriv
  have h0 := hf.2.2.2.2.2.2.2.1
  have hm (y) (hy : y ∈ s) : 0 < m y :=
    hw (bandHit p n a y x) (hf.2.2.2.2.2.2.2.2.2.2.2.1 y hy).2.2.2
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hd : 0 < d := div_pos (cappedRadius_pos hS (by positivity) hx.1.1) hr
  exact ⟨band_entry_drop hf hm hc.continuous hi θ T Y,
    fun _ hb => band_switch_identity hr hf hm hb hc hi hi' θ P,
    band_switch_sum hm h0 hθ hd hD hP hy hk hs hn hone hJ L T⟩

end RemovableSingularityLean.Weights
