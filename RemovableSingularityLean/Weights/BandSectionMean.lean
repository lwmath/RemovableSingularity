/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrating the mean and testing the constant field

§6. The scalar kernel on the running interval
is exactly the density of the interior term tested against one.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : ℝ → ℝ}

theorem band_section_mean (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (hr : r i = 0)
    (V : ℝ → E) : IntegrableOn (fun t => bandDensity k θ s r m t •
      bandMean (s.filter fun y => r y ≤ t) m V) (Ioc 0 T) := by
  let U := fun t => s.filter fun y => r y ≤ t
  have hm' : Measurable (fun t => ∑ y ∈ U t, m y) := by
    simp only [U,sum_filter]
    exact Finset.measurable_fun_sum _ fun y _ => Measurable.ite
      (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  have hv : StronglyMeasurable (fun t => bandMean (U t) m V) := by
    refine hm'.inv.stronglyMeasurable.smul ?_
    simp only [U,sum_filter]
    exact Finset.stronglyMeasurable_fun_sum _ fun y _ => StronglyMeasurable.ite
      (measurableSet_le measurable_const measurable_id)
      stronglyMeasurable_const stronglyMeasurable_const
  obtain ⟨z,_,hz⟩ := s.exists_max_image (fun y => ‖V y‖) ⟨i,hi⟩
  refine Integrable.smul_bdd (band_section hk hint hs hone hθ ht hm hi hr)
    ‖V z‖ hv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  exact band_mean_bound hm hz (filter_subset _ _) (mem_filter.mpr ⟨hi,hr.trans_le h.1.le⟩)

theorem band_interior_one (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (hr : r i = 0)
    (k : ℝ → ℝ) (θ T : ℝ) :
    bandInterior k θ s r m T (fun _ => (1:ℝ)) = ∫ t in Ioc 0 T, bandDensity k θ s r m t := by
  refine setIntegral_congr_fun measurableSet_Ioc fun t h => ?_
  have hp := sum_pos (fun y hy => hm y (mem_filter.mp hy).1)
    (show (s.filter fun y => r y ≤ t).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,hr.trans_le h.1.le⟩⟩)
  simp only [bandMean,bandDensity,smul_eq_mul,mul_one,inv_mul_cancel₀ hp.ne']

theorem band_interior_bound (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (hr : r i = 0)
    (hn : ∀ v, 0 ≤ k v) {V : ℝ → E} {C : ℝ} (hv : ∀ y ∈ s, ‖V y‖ ≤ C) :
    0 ≤ bandInterior k θ s r m T (fun _ => (1:ℝ)) ∧
    ‖bandInterior k θ s r m T V‖ ≤ bandInterior k θ s r m T (fun _ => (1:ℝ)) * C := by
  have hd (t) (h : t ∈ Ioc 0 T) : 0 ≤ bandDensity k θ s r m t :=
    mul_nonneg (hn _) (div_nonneg hθ.le h.1.le)
  rw [band_interior_one hm hi hr,← integral_mul_const]
  refine ⟨setIntegral_nonneg measurableSet_Ioc hd,norm_integral_le_of_norm_le
    (Integrable.mul_const (band_section hk hint hs hone hθ ht hm hi hr) C) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  change ‖bandDensity k θ s r m t • _‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (hd t h)]
  exact mul_le_mul_of_nonneg_left (band_mean_bound hm hv (filter_subset _ _)
    (mem_filter.mpr ⟨hi,hr.trans_le h.1.le⟩)) (hd t h)

end RemovableSingularityLean.Weights
