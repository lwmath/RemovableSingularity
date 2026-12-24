/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLabel

/-!
# Passing the derivative through a moving jump at a regular bias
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

theorem band_label_derivative (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) {u : Bias} (hu : Set.InjOn (fun b => entryTime 0 b u) s)
    (ht : entryTime 0 y u ≠ T) (hk : ContDiff ℝ 1 k) (hi : Integrable k) (θ : ℝ) :
    let df := fun r => fderiv ℝ (bandFractionProfile s W p n a k θ y u r) x
    IntegrableOn df (Ioc 0 1) ∧ HasFDerivAt (bandLabel s W p n a k θ T y u)
      (if entryTime 0 y u < T then ∫ r in Ioc 0 1, df r else 0) x := by
  intro df
  let w := fun b z => bandMass W (p z) (n z) (a b z)
  let t := fun z => entryTime 0 (a y z) u
  let σ := fun z => ∑ b ∈ s with entryTime 0 (a b z) u < t z, w b z
  obtain ⟨hσ,hm,hc,hs,hp,htp⟩ := band_fraction_inputs hf hw hreg hy hne hu
  obtain ⟨hint,hd⟩ := band_fraction_differentiate hk hi hσ hm hc hs hp htp θ
  have he : t x = entryTime 0 y u := by unfold t; rw [hf.2.2.2.2.2.2.2.2.2.1 y hy]
  refine ⟨hint,?_⟩
  rcases ht.lt_or_gt with h|h
  · rw [ite_eq_left h]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (he.trans_lt h))] with z hz
    exact (band_label_value hy hne u z).trans (ite_eq_left hz)
  · rw [ite_eq_right h.not_gt]
    refine (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (h.trans_eq he.symm))] with z hz
    exact (band_label_value hy hne u z).trans (ite_eq_right hz.not_gt)

end RemovableSingularityLean.Weights
