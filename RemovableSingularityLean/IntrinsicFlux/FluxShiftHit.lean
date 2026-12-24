/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWalk
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith

/-!
# Length of the starts reaching a fixed crossing

§5. Reflect the starting coordinate to the distance traveled
before reaching the end of the last arc. Equal distances give walks
to its midpoint with the same displacement. Backward uniqueness then
separates the distance sets, including those from repeated laps.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory Function

/-- The walk hits the terminal end of arc j strictly between times zero and T. -/
@[expose] def FluxShiftHit {ι : Type} (L : ι → ℝ) (R : ι → ι → Prop) (T : ℝ)
    (p : List ι) (i j : ι) (x : ℝ) : Prop :=
  p.head? = some i ∧ p.getLast? = some j ∧ p.IsChain R ∧
    (∀ k ∈ p, 0 < L k) ∧ x ∈ Ioo 0 (L i) ∧ (p.map L).sum - x ∈ Ioo 0 T

variable {ι : Type} {L : ι → ℝ} {R : ι → ι → Prop}

theorem flux_shift_hit_measurable (L : ι → ℝ) (R : ι → ι → Prop) (T : ℝ)
    (p : List ι) (i j : ι) : MeasurableSet {x | FluxShiftHit L R T p i j x} :=
  (MeasurableSet.const (p.head? = some i)).inter
    ((MeasurableSet.const (p.getLast? = some j)).inter
      ((MeasurableSet.const (p.IsChain R)).inter
        ((MeasurableSet.const (∀ k ∈ p, 0 < L k)).inter
          (measurableSet_Ioo.inter (measurableSet_Ioo.preimage (measurable_const.sub measurable_id))))))

private theorem flux_shift_hit_midpoint {T d : ℝ} {p : List ι} {i j : ι}
    (h : FluxShiftHit L R T p i j ((p.map L).sum - d)) :
    FluxShiftWalk L R (d - L j / 2) p i j ((p.map L).sum - d) (L j / 2) := by
  obtain ⟨hi,hj,hc,hL,hx,_⟩ := h
  have hp := hL j (List.mem_of_getLast? hj)
  exact ⟨hi,hj,hc,hL,hx,⟨half_pos hp,half_lt_self hp⟩,by linarith only⟩

theorem flux_shift_hit_length [Countable ι] (h₂ : ∀ i j k, R i k → R j k → i = j)
    (T : ℝ) (j : ι) :
    (∑' i, ∑' p, volume {x | FluxShiftHit L R T p i j x}) ≤ ENNReal.ofReal T := by
  let B := fun a : ι × List ι =>
    {d | FluxShiftHit L R T a.2 a.1 j ((a.2.map L).sum - d)}
  have hm (a) : MeasurableSet (B a) :=
    (flux_shift_hit_measurable L R T a.2 a.1 j).preimage (measurable_const.sub measurable_id)
  have he (a) : volume (B a) = volume {x | FluxShiftHit L R T a.2 a.1 j x} :=
    (volume.measurePreserving_sub_left (a.2.map L).sum).measure_preimage
      (flux_shift_hit_measurable L R T a.2 a.1 j).nullMeasurableSet
  have hd : Pairwise (Disjoint on B) := by
    intro a b hab
    refine disjoint_left.mpr fun d ha hb => ?_
    obtain ⟨hp,hi,_⟩ := flux_shift_walk_backward h₂
      (flux_shift_hit_midpoint ha) (flux_shift_hit_midpoint hb)
    exact hab (Prod.ext hi hp)
  have hsub : (⋃ a, B a) ⊆ Ioo 0 T := by
    intro d h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    simpa only [sub_sub_cancel] using ha.2.2.2.2.2
  calc
    _ = ∑' a, volume (B a) := by
      rw [tsum_prod']
      exact tsum_congr fun i => tsum_congr fun p => (he (i,p)).symm
    _ = volume (⋃ a, B a) := (measure_iUnion hd hm).symm
    _ ≤ volume (Ioo 0 T) := measure_mono hsub
    _ = _ := by rw [Real.volume_Ioo,sub_zero]

end RemovableSingularityLean.IntrinsicFlux
