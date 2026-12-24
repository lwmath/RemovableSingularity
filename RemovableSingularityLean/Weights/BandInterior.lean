/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandKernelStart
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The interior operator at a fixed bias

§6. Integrate the weighted mean against the kernel
on the running interval. Its expansion has the same predecessor
sets as the cumulative update.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

@[expose] noncomputable def bandInterior (k : ℝ → ℝ) (θ : ℝ)
    (s : Finset ι) (r m : ι → ℝ) (T : ℝ) (V : ι → E) : E :=
  ∫ t in Ioc 0 T, (k (-log ((∑ y ∈ s with r y ≤ t, m y) * t ^ θ)) * (θ / t)) •
    bandMean (s.filter fun y => r y ≤ t) m V

theorem band_interior (hk : Continuous k) (hi : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    {r m : ι → ℝ} (hm : ∀ y ∈ s, 0 < m y) (hx : i ∈ s) (hr : r i = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y) (hinj : Set.InjOn r s)
    (hT : ∀ y ∈ s, r y ≠ T) (V : ι → E) :
    let A := s.filter fun y => y ≠ i ∧ r y < T
    let P := fun y => s.filter fun a => r a < r y
    bandInterior k θ s r m T V = (1 - cumulative k (-log (m i * T ^ θ))) • V i +
      ∑ y ∈ A, (bandKernelTail k θ ((∑ a ∈ P y, m a) + m y) (r y) T •
          bandMean (insert y (P y)) m V -
        bandKernelTail k θ (∑ a ∈ P y, m a) (r y) T • bandMean (P y) m V) := by
  intro A P
  let F := fun (U : Finset ι) (t : ℝ) =>
    (k (-log ((∑ y ∈ U, m y) * t ^ θ)) * (θ / t)) • bandMean U m V
  have hi' (U) (hu : U ⊆ s) (h : i ∈ U) : IntegrableOn (F U) (Ioc 0 T) :=
    Integrable.smul_const (band_kernel_start hk hi hs hone
      (sum_pos (fun z hz => hm z (hu hz)) ⟨i,h⟩) hθ ht).1 _
  refine (band_integral_entries F hx hr hp hinj hT hi').trans ?_
  dsimp only [F]
  rw [integral_smul_const,sum_singleton,show bandMean {i} m V = V i from by
    simp only [bandMean,sum_singleton,inv_smul_smul₀ (hm i hx).ne'] ]
  rw [← (band_kernel_start hk hi hs hone (hm i hx) hθ ht).2]
  refine congrArg (bandKernelTail k θ (m i) 0 T • V i + ·) (sum_congr rfl ?_)
  intro y _
  have hn : y ∉ s.filter fun z => r z < r y := fun h => (mem_filter.mp h).2.false
  rw [integral_smul_const,integral_smul_const,sum_insert hn,add_comm (m y)]
  rfl

end RemovableSingularityLean.Weights
