/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFractionUpdate
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularity of the pre-entry mass at distinct arrival times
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

theorem band_fraction_inputs (hf : bandFrame S M δ i x p n s a)
    (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hy : y ∈ s) (hne : y ≠ 0) {u : Bias} (hu : Set.InjOn (fun b => entryTime 0 b u) s) :
    let w := fun b z => bandMass W (p z) (n z) (a b z)
    let t := fun z => entryTime 0 (a y z) u
    let σ := fun z => ∑ b ∈ s with entryTime 0 (a b z) u < t z, w b z
    ContDiffAt ℝ 1 σ x ∧ ContDiffAt ℝ 1 (w y) x ∧ ContDiffAt ℝ 1 t x ∧
      0 < σ x ∧ 0 < w y x ∧ 0 < t x := by
  intro w t σ
  have hc := hf.2.2.2.2.2.2.2.2.2.2.2.1
  have ha := hf.2.2.2.2.2.2.2.2.2.1
  have h0 := hf.2.2.2.2.2.2.2.1
  have hm (b) (hb : b ∈ s) : ContDiffAt ℝ 1 (w b) x :=
    hreg _ _ (hc b hb).2.1 (hc b hb).2.2.1 (hc b hb).2.2.2
  have hp (b) (hb : b ∈ s) : 0 < w b x :=
    hw (bandHit p n a b x) (hc b hb).2.2.2
  have hσ : σ =ᶠ[𝓝 x] fun z => ∑ b ∈ preceding s 0 y u, w b z := by
    filter_upwards [band_fraction_order hf hy hu] with z hz
    unfold σ t
    rw [hz]
  have ht := (ha y hy).trans_ne hne
  refine ⟨?_,hm y hy,?_,?_,hp y hy,entryTime_pos ht u⟩
  · exact (ContDiffAt.sum fun b hb => hm b (Finset.mem_filter.mp hb).1).congr_of_eventuallyEq hσ
  · have hd := (hc y hy).1
    have hz : ContDiffAt ℝ 1 (fun _ : E3 => (0 : ℝ)) x := contDiffAt_const
    rcases ht.lt_or_gt with h|h
    · refine (hz.sub hd |>.div_const (u : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with z hz
      unfold t
      rw [entryTime, ite_eq_right hz.not_gt]
    · refine ((hd.sub hz).div_const (1-(u : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with z hz
      unfold t
      rw [entryTime, ite_eq_left hz]
  · have h := entryMass_pos (m := fun b => w b x) hp h0 hne u (le_refl 0)
    rw [entryMass,add_zero] at h
    rw [hσ.self_of_nhds]
    exact h

end RemovableSingularityLean.Weights
