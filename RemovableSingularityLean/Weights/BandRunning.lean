/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandIntegralEntries
public import RemovableSingularityLean.Weights.BandEntryDerivative

/-!
# The cumulative update as a finite sum of moving tails

§6. Labels stay fixed when the mass and the entry
time move. Each tail uses the mass strictly before the entry
and the mass just after the entry.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
  {k : ℝ → ℝ} {B θ T : ℝ}

@[expose] noncomputable def bandRunning (k : ℝ → ℝ) (θ : ℝ)
    (s : Finset ι) (r m : ι → ℝ) (T : ℝ) : ℝ :=
  ∫ t in Ioc 0 T, θ * ((cumulative k
    (-log ((∑ z ∈ s with r z ≤ t, m z) * t ^ θ)) - 1) / t)

theorem band_running (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    {r m : ι → ℝ} (hm : ∀ y ∈ s, 0 < m y) (hx : i ∈ s) (hr : r i = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y) (hinj : Set.InjOn r s)
    (hT : ∀ y ∈ s, r y ≠ T) :
    bandRunning k θ s r m T = bandMoving k θ (m i) T +
      ∑ y ∈ s with y ≠ i ∧ r y < T, bandEntry k θ
        (∑ z ∈ s with r z < r y, m z) (m y) (r y) T := by
  let F := fun (U : Finset ι) (t : ℝ) =>
    θ * ((cumulative k (-log ((∑ z ∈ U, m z) * t ^ θ)) - 1) / t)
  have hi' (U) (hu : U ⊆ s) (h : i ∈ U) : IntegrableOn (F U) (Ioc 0 T) :=
    (band_primitive_integral hi hs hone hθ (sum_pos (fun z hz => hm z (hu hz)) ⟨i,h⟩) ht).1
  refine (band_integral_entries F hx hr hp hinj hT hi').trans ?_
  dsimp only [F]
  rw [sum_singleton]
  refine congrArg (bandMoving k θ (m i) T + ·) (sum_congr rfl ?_)
  intro y _
  have hn : y ∉ s.filter fun z => r z < r y := fun h => (mem_filter.mp h).2.false
  rw [sum_insert hn,add_comm (m y)]
  rfl

end RemovableSingularityLean.Weights
