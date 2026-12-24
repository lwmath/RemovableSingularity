/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSectionMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Subtracting a common field

§6. A constant radial vector is multiplied by
the scalar coefficient of the interior or boundary operator.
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

theorem band_interior_sub [CompleteSpace E] (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (hr : r i = 0)
    (V : ℝ → E) (Q : E) :
    bandInterior k θ s r m T (fun y => V y - Q) =
      bandInterior k θ s r m T V - bandInterior k θ s r m T (fun _ => (1:ℝ)) • Q := by
  have he (U : Finset ℝ) (hu : U ⊆ s) (h : i ∈ U) :
      bandMean U m (fun y => V y - Q) = bandMean U m V - Q := by
    have hp := sum_pos (fun y hy => hm y (hu hy)) (show U.Nonempty from ⟨i,h⟩)
    simp only [bandMean,smul_sub,sum_sub_distrib,← sum_smul,inv_smul_smul₀ hp.ne']
  rw [band_interior_one hm hi hr,← integral_smul_const]
  have hV := band_section_mean hk hint hs hone hθ ht hm hi hr V
  have hQ := Integrable.smul_const (band_section hk hint hs hone hθ ht hm hi hr) Q
  unfold bandInterior
  unfold bandDensity at hV hQ ⊢
  rw [← integral_sub hV hQ]
  refine setIntegral_congr_fun measurableSet_Ioc fun t h => ?_
  rw [he (s.filter fun y => r y ≤ t) (filter_subset _ _) (mem_filter.mpr ⟨hi,hr.trans_le h.1.le⟩),smul_sub]

theorem band_boundary_sub (k : ℝ → ℝ) (θ : ℝ) (s : Finset ℝ) (i : ℝ)
    (r m : ℝ → ℝ) (T : ℝ) (Y : ℝ → E) (Q : E) :
    bandBoundary k θ s i r m T (fun y => Y y - Q) =
      bandBoundary k θ s i r m T Y - bandBoundary k θ s i r m T (fun _ => (1:ℝ)) • Q := by
  simp only [bandBoundary,smul_sub,sum_sub_distrib,smul_eq_mul,mul_one,sum_smul]

end RemovableSingularityLean.Weights
