/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBiasDerivative
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Integrable kernel and bounded means on running intervals

§6. Each time section uses one of finitely many
positive masses. This also covers coinciding entry times.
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

@[expose] noncomputable def bandDensity (k : ℝ → ℝ) (θ : ℝ) (s : Finset ℝ)
    (r m : ℝ → ℝ) (t : ℝ) : ℝ :=
  k (-log ((∑ y ∈ s with r y ≤ t, m y) * t ^ θ)) * (θ / t)

theorem band_section (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (hr : r i = 0) :
    IntegrableOn (bandDensity k θ s r m) (Ioc 0 T) := by
  let A := s.powerset.filter fun U => i ∈ U
  let F := fun (U : Finset ℝ) (t : ℝ) => k (-log ((∑ y ∈ U, m y) * t ^ θ)) * (θ / t)
  have he (U) (hu : U ∈ A) : IntegrableOn (fun t => ‖F U t‖) (Ioc 0 T) := by
    obtain ⟨hu',hx⟩ := mem_filter.mp hu
    exact (band_kernel_start hk hint hs hone
      (sum_pos (fun y hy => hm y (mem_powerset.mp hu' hy)) ⟨i,hx⟩) hθ ht).1.norm
  have hm' : Measurable (fun t => ∑ y ∈ s with r y ≤ t, m y) := by
    simp only [sum_filter]
    exact Finset.measurable_fun_sum _ fun y _ => Measurable.ite
      (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  have hf : Measurable (bandDensity k θ s r m) :=
    (hk.measurable.comp (hm'.mul (measurable_id.pow_const θ)).log.neg).mul
      (measurable_const.div measurable_id)
  refine (integrable_finsetSum _ he).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  have hu : (s.filter fun y => r y ≤ t) ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_filter.mpr ⟨hi,hr.trans_le h.1.le⟩⟩
  exact single_le_sum (f := fun U => ‖F U t‖) (fun _ _ => norm_nonneg _) hu

theorem band_mean_bound (hm : ∀ y ∈ s, 0 < m y) {V : ℝ → E} {C : ℝ}
    (hv : ∀ y ∈ s, ‖V y‖ ≤ C) {U : Finset ℝ} (hU : U ⊆ s) (h : i ∈ U) :
    ‖bandMean U m V‖ ≤ C := by
  have hp := sum_pos (fun y hy => hm y (hU hy)) (show U.Nonempty from ⟨i,h⟩)
  rw [bandMean,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_le_iff₀ hp,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
  rw [norm_smul,Real.norm_of_nonneg (hm y (hU hy)).le]
  exact mul_le_mul_of_nonneg_left (hv y (hU hy)) (hm y (hU hy)).le

end RemovableSingularityLean.Weights
