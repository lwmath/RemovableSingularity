/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRunning
public import RemovableSingularityLean.Weights.BandPhi
import Mathlib.Tactic.Linarith

/-!
# The running integral on the actual normal segment

§6. A fixed finite list of labels
may include extra hits beyond the two ends of the segment.
They cannot enter before the cutoff.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {ι : Type*} {s : Finset ι} {i : ι}
  {k : ℝ → ℝ} {B θ T : ℝ}

theorem band_entry_bound {a t : ℝ} {u : Bias} (ht : 0 ≤ t)
    (ha : entryTime 0 a u ≤ t) : |a| ≤ t := by
  obtain ⟨hl,hr⟩ := (entryTime_le_iff _ _ _ ht).mp ha
  have hh := mul_le_mul_of_nonneg_right (bias_lt_one u).le ht
  have hh' := mul_nonneg (bias_pos u).le ht
  exact abs_le.mpr ⟨by linarith only [hl,hh],by linarith only [hr,hh']⟩

theorem band_phi_labels {S : Set E3} {x n : E3} {L : ℝ}
    {a : ι → ℝ} (ha : Set.InjOn a s)
    (hS : ∀ t, t ∈ bandAtoms S x n (bandLength L) ↔
      t ∈ s.image a ∧ |t| ≤ bandLength L)
    (W : E3 → ℝ) (k : ℝ → ℝ) (θ J : ℝ) :
    bandPhi S W k θ L J x n = L + θ * log (bandLength L) +
      ∫ u : Bias, bandRunning (scaledKernel k L J) θ s (fun y => entryTime 0 (a y) u)
        (fun y => bandMass W x n (a y)) (bandLength L) ∂biasMeasure := by
  have hf : (bandAtoms S x n (bandLength L)).Finite :=
    (s.image a).finite_toSet.subset fun t ht => ((hS t).mp ht).1
  unfold bandPhi
  dsimp only
  rw [← integral_const_mul]
  refine congrArg (_ + ·) (integral_congr_ae (Eventually.of_forall fun u => ?_))
  unfold bandRunning
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [bandSigma,intervalMass_eq_sum_entries _ _ _ _ ht.1.le]
  have he : (bandSupport S x n (bandLength L)).filter (fun z => entryTime 0 z u ≤ t) =
      (s.image a).filter (fun z => entryTime 0 z u ≤ t) := by
    ext z
    rw [mem_filter,mem_band_support hf,hS,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(band_entry_bound ht.1.le h.2).trans ht.2⟩,h.2⟩⟩
  rw [he,filter_image,sum_image (ha.mono (Finset.coe_subset.mpr (filter_subset _ _)))]

end RemovableSingularityLean.Weights
