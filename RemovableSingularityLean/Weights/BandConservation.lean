/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBiasDerivative
import Mathlib.Tactic.Ring

/-!
# Conservation at fixed entry times

§6. Each weighted mean of the constant one equals one.
At each entry, the jump cancels the two lower endpoint terms
from the interior integrals. The upper endpoint terms telescope.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset MeasureTheory Real OrderedLine

theorem band_conservation {s : Finset ℝ} {i : ℝ} {r m k : ℝ → ℝ} {B θ T : ℝ}
    (hk : Continuous k) (hint : Integrable k) (hs : Function.support k ⊆ Set.Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s) (hr : r i = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y) (hinj : Set.InjOn r s) (hT : ∀ y ∈ s, r y ≠ T) :
    bandInterior k θ s r m T (fun _ => (1 : ℝ)) +
      bandBoundary k θ s i r m T (fun _ => (1 : ℝ)) =
        1 - cumulative k (-log ((∑ z ∈ s with r z ≤ T, m z) * T ^ θ)) := by
  let F := fun U : Finset ℝ => 1 - cumulative k (-log ((∑ z ∈ U, m z) * T ^ θ))
  have hmean (U : Finset ℝ) (hu : U ⊆ s) (hx : i ∈ U) :
      bandMean U m (fun _ => (1 : ℝ)) = 1 := by
    have hu' := sum_pos (fun z hz => hm z (hu hz)) (show U.Nonempty from ⟨i, hx⟩)
    simp only [bandMean, smul_eq_mul, mul_one, inv_mul_cancel₀ hu'.ne']
  change _ = F (s.filter fun z => r z ≤ T)
  rw [band_entries F hi hr hp hinj hT (show T ∈ Set.Ioc 0 T from ⟨ht, le_rfl⟩),
    show F {i} = 1 - cumulative k (-log (m i * T ^ θ)) by simp only [F, sum_singleton],
    band_interior hk hint hs hone hθ ht hm hi hr hp hinj hT, bandBoundary]
  dsimp only
  rw [smul_eq_mul, mul_one, add_assoc, ← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro y hy
  obtain ⟨hy', hne, hlt⟩ := mem_filter.mp hy
  have hpos := hp y hy' hne
  let P := s.filter fun z => r z < r y
  have hP : P ⊆ s := filter_subset _ _
  have hx : i ∈ P := mem_filter.mpr ⟨hi, hr.trans_lt hpos⟩
  have hn : y ∉ P := fun h => (mem_filter.mp h).2.false
  have hσ : 0 < ∑ z ∈ P, m z := sum_pos (fun z hz => hm z (hP hz)) ⟨i, hx⟩
  rw [Set.indicator_of_mem (show T ∈ Set.Ici (r y) from hlt.le), hmean P hP hx,
    hmean (insert y P) (insert_subset hy' hP) (mem_insert_of_mem hx)]
  simp only [smul_eq_mul, mul_one, F, bandKernelTail, bandJump]
  rw [sum_insert hn, add_comm (m y), integral_fixed_mass hk hint (add_pos hσ (hm y hy')) hpos hlt.le,
    integral_fixed_mass hk hint hσ hpos hlt.le]
  dsimp only [P]
  ring

end RemovableSingularityLean.Weights
