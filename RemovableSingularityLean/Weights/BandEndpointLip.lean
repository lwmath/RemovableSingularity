/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabelEndpoints
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local Lipschitz bounds for the clipped endpoints

§6. The stop and each meeting time are C¹ near
the marked point. Taking their minimum and clipping to the bias interval
preserves a local Lipschitz bound even when the endpoints coincide.
-/

public section

namespace RemovableSingularityLean.Weights

open scoped NNReal Topology

theorem band_endpoint_lip {x : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (ha : ∀ c ∈ s, ContDiffAt ℝ 1 (a c) x) (hi : ∀ c ∈ s, a c x = c)
    (T : ℝ) {y : ℝ} (hy : y ∈ s) (hne : y ≠ 0) :
    let h := bandLabelStop a T y
    (∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧ LipschitzOnWith K (bandClipBias h) V) ∧
      ∀ b ∈ bandOpposite s y, ∃ (K : ℝ≥0) (V : Set E3), V ∈ 𝓝 x ∧
        LipschitzOnWith K (bandClipBias (fun z => min (bandLabelMeet a y b z) (h z))) V := by
  intro h
  have hay := (hi y hy).trans_ne hne
  have cy := (ha y hy).abs hay
  have ch : ContDiffAt ℝ 1 h x := contDiffAt_const.sub (cy.div_const T)
  constructor
  · obtain ⟨K,V,hV,hK⟩ := ch.exists_lipschitzOnWith
    exact ⟨1*K,V,hV,((LipschitzWith.id.min_const (3/4)).const_max (1/4)).comp_lipschitzOnWith hK⟩
  intro b hb
  have hbs := band_opposite_subset s y hb
  have hb0 : b ≠ 0 := by
    unfold bandOpposite at hb
    split at hb
    · exact (Finset.mem_filter.mp hb).2.ne
    · exact (Finset.mem_filter.mp hb).2.ne'
  have cb := (ha b hbs).abs ((hi b hbs).trans_ne hb0)
  have cm : ContDiffAt ℝ 1 (bandLabelMeet a y b) x :=
    cb.div (cy.add cb) (add_pos_of_pos_of_nonneg (abs_pos.mpr hay) (abs_nonneg _)).ne'
  obtain ⟨K,V,hV,hK⟩ := (cm.prodMk ch).exists_lipschitzOnWith
  exact ⟨1*K,V,hV,((lipschitzWith_min.min_const (3/4)).const_max (1/4)).comp_lipschitzOnWith hK⟩

end RemovableSingularityLean.Weights
