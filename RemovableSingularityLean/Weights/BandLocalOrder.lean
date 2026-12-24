/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandStable

/-!
# The local expansion with fixed predecessor sets

§6. No separation uniform in the bias is needed here.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [TopologicalSpace X] {x : X}

theorem band_local_order (hi : Integrable k) (hs : Function.support k ⊆ Iic B)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    {r m : ι → X → ℝ} (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z)
    (hx : i ∈ s) (hr : ∀ᶠ z in 𝓝 x, r i z = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y x) (hc : ∀ y ∈ s, ContinuousAt (r y) x)
    (hinj : Set.InjOn (fun y => r y x) s) (hT : ∀ y ∈ s, r y x ≠ T) :
    let A := s.filter fun y => y ≠ i ∧ r y x < T
    let P := fun y => s.filter fun a => r a x < r y x
    ∀ᶠ z in 𝓝 x, bandRunning k θ s (fun y => r y z) (fun y => m y z) T =
      bandMoving k θ (m i z) T + ∑ y ∈ A, bandEntry k θ
        (∑ a ∈ P y, m a z) (m y z) (r y z) T := by
  intro A P
  filter_upwards [hm,hr,band_stable hx hr hp hc hinj hT] with z hz hz' h
  obtain ⟨hpos,inj,hcut,hA,hP⟩ := h
  rw [band_running hi hs hone hθ ht hz hx hz' hpos inj hcut,hA]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro y hy
  rw [hP y hy]

end RemovableSingularityLean.Weights
