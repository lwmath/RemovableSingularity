/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFieldLimit
import Mathlib.Topology.Algebra.Field

/-!
# Continuity of the differential at almost every bias

§6. Exclude exceptional biases only at the base point.
Nearby centers need no common gap between consecutive entries.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] {x : X} {a m : ℝ → X → ℝ} {V D : ℝ → X → E}

theorem band_bias_limit [CompleteSpace E] (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hi : i ∈ s)
    (ha : Set.InjOn (fun y => a y x) s) (h0 : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z) (hc : ∀ y ∈ s, ContinuousAt (a y) x)
    (hmc : ∀ y ∈ s, ContinuousAt (m y) x) (hv : ∀ y ∈ s, ContinuousAt (V y) x)
    (hd : ∀ y ∈ s, y ≠ i → ContinuousAt (D y) x) :
    ∀ᵐ u ∂biasMeasure, ContinuousAt (fun z =>
      bandDifferential k θ s i (fun y => a y z) (fun y => m y z) T
        (fun y => V y z) (fun y => D y z) u) x := by
  refine (ae_good_entries (s.image fun y => a y x) 0 (WithTop.coe_pos.mpr ht)).mono ?_
  rintro u ⟨hu,hu'⟩
  let r := fun y z => entryTime 0 (a y z) u
  have he (y) (hy : y ∈ s) (hne : y ≠ i) : a y x ≠ 0 :=
    fun h => hne (ha hy hi (h.trans h0.self_of_nhds.symm))
  have hr : r i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h0] with z hz
    simp only [r,hz,entryTime_self]
  have hc' (y) (hy : y ∈ s) : ContinuousAt (r y) x := by
    by_cases h : y = i
    · subst y
      exact continuousAt_const.congr hr.symm
    rcases (he y hy h).lt_or_gt with hneg|hpos
    · refine ((continuousAt_const (y := (0:ℝ)) |>.sub (hc y hy)).div_const (u : ℝ)).congr ?_
      filter_upwards [(hc y hy).eventually (Iio_mem_nhds hneg)] with z hz
      simp only [Pi.sub_apply,r,entryTime,ite_eq_right (not_lt_of_ge (le_of_lt hz))]
    refine (((hc y hy).sub (continuousAt_const (y := (0:ℝ)))).div_const (1-(u : ℝ))).congr ?_
    filter_upwards [(hc y hy).eventually (Ioi_mem_nhds hpos)] with z hz
    simp only [Pi.sub_apply,r,entryTime,ite_eq_left hz]
  have hmem (y) (hy : y ∈ s) : a y x ∈ s.image fun b => a b x := mem_image_of_mem _ hy
  obtain ⟨hH,hA⟩ := band_field_limit hk hint hs hone hθ ht hm hi (r := r) hr
    (fun y hy h => entryTime_pos (he y hy h) u) hc'
    (fun y hy b hb h => ha hy hb (hu (hmem y hy) (hmem b hb) h))
    (fun y hy h => hu' _ (hmem y hy) (congrArg WithTop.some h)) hmc hv hd
  exact hH.neg.add (continuousAt_const.smul hA)

end RemovableSingularityLean.Weights
