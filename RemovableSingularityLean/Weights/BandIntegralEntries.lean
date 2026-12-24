/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandEntries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating the running sum of entries

§6. Each entry contributes an integral from its
own time to T. This applies to the update and the interior part
of its derivative, with the same predecessor sets in both.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

theorem band_integral_entries {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {s : Finset ι} {r : ι → ℝ} {x : ι} {T : ℝ}
    (F : Finset ι → ℝ → E) (hx : x ∈ s) (hr : r x = 0)
    (hp : ∀ y ∈ s, y ≠ x → 0 < r y) (hinj : Set.InjOn r s)
    (hT : ∀ y ∈ s, r y ≠ T)
    (hi : ∀ U ⊆ s, x ∈ U → IntegrableOn (F U) (Ioc 0 T)) :
    let A := s.filter fun y => y ≠ x ∧ r y < T
    let P := fun y => s.filter fun z => r z < r y
    (∫ t in Ioc 0 T, F (s.filter fun z => r z ≤ t) t) = (∫ t in Ioc 0 T, F {x} t) +
      ∑ y ∈ A, ((∫ t in Ioc (r y) T, F (insert y (P y)) t) -
        ∫ t in Ioc (r y) T, F (P y) t) := by
  intro A P
  let G := fun y => (Ici (r y)).indicator (fun t => F (insert y (P y)) t - F (P y) t)
  have he (y) (hy : y ∈ A) :
      0 < r y ∧ IntegrableOn (F (insert y (P y))) (Ioc 0 T) ∧
        IntegrableOn (F (P y)) (Ioc 0 T) := by
    obtain ⟨hy',hne,_⟩ := mem_filter.mp hy
    have hpos := hp y hy' hne
    have hxp : x ∈ P y := mem_filter.mpr ⟨hx,hr.trans_lt hpos⟩
    exact ⟨hpos,hi _ (insert_subset hy' (filter_subset _ _)) (mem_insert_of_mem hxp),
      hi _ (filter_subset _ _) hxp⟩
  have hi' (y) (hy : y ∈ A) : IntegrableOn (G y) (Ioc 0 T) :=
    ((he y hy).2.1.sub (he y hy).2.2).indicator measurableSet_Ici
  have hs : (∫ t in Ioc 0 T, F (s.filter fun z => r z ≤ t) t) =
      ∫ t in Ioc 0 T, F {x} t + ∑ y ∈ A, G y t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have h := band_entries (fun U => F U t) hx hr hp hinj hT ht
    simpa only [G,P,A,Set.indicator] using h
  rw [hs,integral_add (hi _ (singleton_subset_iff.mpr hx) (mem_singleton_self _))
    (integrable_finsetSum _ hi'),integral_finsetSum _ hi']
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro y hy
  obtain ⟨hpos,h₁,h₂⟩ := he y hy
  have he' : Ioc 0 T ∩ Ici (r y) = Icc (r y) T := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hpos.trans_le h.1,h.2⟩,h.1⟩⟩
  unfold G
  rw [setIntegral_indicator measurableSet_Ici,he',integral_Icc_eq_integral_Ioc,
    integral_sub (h₁.mono_set (Ioc_subset_Ioc_left hpos.le))
      (h₂.mono_set (Ioc_subset_Ioc_left hpos.le))]

end RemovableSingularityLean.Weights
