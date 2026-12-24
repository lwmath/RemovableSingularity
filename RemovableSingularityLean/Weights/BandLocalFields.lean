/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandStable
public import RemovableSingularityLean.Weights.BandBiasDerivative

/-!
# Local formulas for both terms of the derivative

§6. Both expansions use the same fixed list of entries
and the same sets before and after each entry.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] {x : X} {r m : ℝ → X → ℝ} {V D : ℝ → X → E}

@[expose] noncomputable def bandTailField (k : ℝ → ℝ) (θ : ℝ) (U : Finset ℝ)
    (m : ℝ → X → ℝ) (t : X → ℝ) (T : ℝ) (V : ℝ → X → E) (z : X) : E :=
  bandKernelTail k θ (∑ y ∈ U, m y z) (t z) T • bandMean U (fun y => m y z) (fun y => V y z)

theorem band_local_fields [CompleteSpace E] (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z)
    (hx : i ∈ s) (hr : ∀ᶠ z in 𝓝 x, r i z = 0)
    (hp : ∀ y ∈ s, y ≠ i → 0 < r y x) (hc : ∀ y ∈ s, ContinuousAt (r y) x)
    (hinj : Set.InjOn (fun y => r y x) s) (hT : ∀ y ∈ s, r y x ≠ T)
    (V D : ℝ → X → E) :
    let A := s.filter fun y => y ≠ i ∧ r y x < T
    let P := fun y => s.filter fun a => r a x < r y x
    ∀ᶠ z in 𝓝 x,
      bandInterior k θ s (fun y => r y z) (fun y => m y z) T (fun y => V y z) =
        (1 - cumulative k (-log (m i z * T ^ θ))) • V i z +
          ∑ y ∈ A, (bandTailField k θ (insert y (P y)) m (r y) T V z -
            bandTailField k θ (P y) m (r y) T V z) ∧
      bandBoundary k θ s i (fun y => r y z) (fun y => m y z) T (fun y => D y z) =
        ∑ y ∈ A, bandJump k θ (∑ b ∈ P y, m b z) (m y z) (r y z) • D y z := by
  intro A P
  filter_upwards [hm,hr,band_stable hx hr hp hc hinj hT] with z hz hz' h
  obtain ⟨hpos,inj,hcut,hA,hP⟩ := h
  constructor
  · rw [band_interior hk hint hs hone hθ ht hz hx hz' hpos inj hcut]
    dsimp only
    rw [hA]
    refine congrArg (_ + ·) (sum_congr rfl ?_)
    intro y hy
    have hn : y ∉ P y := fun h => (mem_filter.mp h).2.false
    rw [hP y hy,bandTailField,bandTailField,sum_insert hn,add_comm (m y z)]
  rw [bandBoundary,hA]
  refine sum_congr rfl fun y hy => ?_
  rw [hP y hy]

end RemovableSingularityLean.Weights
