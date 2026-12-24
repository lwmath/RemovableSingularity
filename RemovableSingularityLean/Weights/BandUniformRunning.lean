/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRunning
import RemovableSingularityLean.OrderedLine.WeightComparison
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A fixed-bias representation of the running integral

§6. Transfer masses from labels to coordinates. The logarithm
of the capped crossing time is Lipschitz in the threshold variable,
so its integral against the kernel exists for every bias.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset MeasureTheory Real OrderedLine
open scoped NNReal

variable {s : Finset ℝ} {a m w k : ℝ → ℝ} {θ T L J : ℝ}

theorem band_uniform_labels (ha : Set.InjOn a s) (hm : ∀ y ∈ s, 0 < m y) :
    ∃ w : ℝ → ℝ, (∀ y ∈ s, w (a y) = m y) ∧ (∀ z ∈ s.image a, 0 < w z) := by
  let w := fun z => m (Function.invFunOn a (s : Set ℝ) z)
  have he (y) (hy : y ∈ s) : w (a y) = m y := congrArg m (ha.leftInvOn_invFunOn hy)
  refine ⟨w, he, ?_⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  exact (he y hy).symm ▸ hm y hy

theorem band_uniform_running (ha : Set.InjOn a s) (hc : 0 ∈ s.image a)
    (he : ∀ y ∈ s, w (a y) = m y) (hw : ∀ z ∈ s.image a, 0 < w z)
    (hθ : 0 < θ) (hT : 0 < T) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hone : ∫ v, k v = 1) (u : Bias) :
    let G := fun v => k v * log (min (firstCrossing hw hc hθ u v) T)
    Integrable G ∧ bandRunning k θ s (fun y => entryTime 0 (a y) u) m T =
      θ * ((∫ v, G v) - log T) := by
  intro G
  constructor
  · have hl : LipschitzWith (⟨θ⁻¹, inv_nonneg.mpr hθ.le⟩ : ℝ≥0)
        (fun v => log (min (firstCrossing hw hc hθ u v) T)) := by
      refine LipschitzWith.of_dist_le_mul fun v z => ?_
      rw [Real.dist_eq, Real.dist_eq]
      refine (log_capLength_contraction (WithTop.coe_pos.mpr hT)
        (firstCrossing_pos hw hc hθ u v) (firstCrossing_pos hw hc hθ u z)).trans ?_
      exact (log_firstCrossing_le hw hc hθ u v z).trans_eq (by rw [div_eq_mul_inv, mul_comm]; rfl)
    have hkc : HasCompactSupport k := .of_support_subset_isCompact isCompact_Icc hs
    exact (hk.mul hl.continuous).integrable_of_hasCompactSupport hkc.mul_right
  · have hmass (t : ℝ) (ht : 0 ≤ t) :
        intervalMass (s.image a) w 0 u t = ∑ y ∈ s with entryTime 0 (a y) u ≤ t, m y := by
      rw [intervalMass_eq_sum_entries _ _ _ _ ht, filter_image,
        sum_image (ha.mono (Finset.coe_subset.mpr (filter_subset _ _)))]
      exact sum_congr rfl fun y hy => he y (mem_filter.mp hy).1
    unfold bandRunning G
    rw [integral_const_mul, ← integral_cumulative_sub_one hw hc hθ u hT hk hs hone]
    refine congrArg (θ * ·) (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
    rw [hmass t ht.1.le]

end RemovableSingularityLean.Weights
