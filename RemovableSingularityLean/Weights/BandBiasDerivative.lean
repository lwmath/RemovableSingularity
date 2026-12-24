/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSignedEntry

/-!
# Differentiating the update for almost every bias

§6. Exclude only the ties and the entries at the
cutoff for the configuration at the given center.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

@[expose] noncomputable def bandBoundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℝ → ℝ) (θ : ℝ) (s : Finset ℝ) (i : ℝ)
    (r m : ℝ → ℝ) (T : ℝ) (D : ℝ → E) : E :=
  ∑ y ∈ s with y ≠ i ∧ r y < T,
    bandJump k θ (∑ z ∈ s with r z < r y, m z) (m y) (r y) • D y

@[expose] noncomputable def bandDifferential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℝ → ℝ) (θ : ℝ) (s : Finset ℝ) (i : ℝ)
    (a m : ℝ → ℝ) (T : ℝ) (V D : ℝ → E) (u : Bias) : E :=
  let r := fun y => entryTime 0 (a y) u
  (-bandInterior k θ s r m T V) + θ • bandBoundary k θ s i r m T D

theorem band_bias_deriv (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    {a m : ℝ → X → ℝ} (hi : i ∈ s)
    (ha : Set.InjOn (fun y => a y x) s) (h0 : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z) (hc : ∀ y ∈ s, ContinuousAt (a y) x)
    {V D : ℝ → X →L[ℝ] ℝ}
    (hv : ∀ y ∈ s, HasFDerivAt (fun z => log (m y z)) (V y) x)
    (hd : ∀ y ∈ s, y ≠ i → HasFDerivAt (fun z => log |a y z|) (D y) x) :
    ∀ᵐ u ∂biasMeasure, HasFDerivAt
      (fun z => bandRunning k θ s (fun y => entryTime 0 (a y z) u) (fun y => m y z) T)
      (bandDifferential k θ s i (fun y => a y x) (fun y => m y x) T V D u) x := by
  refine (ae_good_entries (s.image fun y => a y x) 0 (WithTop.coe_pos.mpr ht)).mono ?_
  rintro u ⟨hu,hu'⟩
  let r := fun y z => entryTime 0 (a y z) u
  have he (y) (hy : y ∈ s) (hne : y ≠ i) : a y x ≠ 0 :=
    fun h => hne (ha hy hi (h.trans h0.self_of_nhds.symm))
  have hr : r i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h0] with z hz
    simp only [r,hz,entryTime_self]
  have hc' (y) (hy : y ∈ s) : ContinuousAt (r y) x := by
    by_cases h : y = i
    · subst y
      exact continuousAt_const.congr hr.symm
    exact (band_signed_entry (he y hy h) (hc y hy) (hd y hy h) u).1
  have hmem (y) (hy : y ∈ s) : a y x ∈ s.image fun b => a b x := mem_image_of_mem _ hy
  exact band_running_deriv hk hint hs hone hθ ht (r := r) hm hi hr
    (fun y hy h => entryTime_pos (he y hy h) u) hc'
    (fun y hy b hb h => ha hy hb (hu (hmem y hy) (hmem b hb) h))
    (fun y hy h => hu' _ (hmem y hy) (congrArg WithTop.some h)) hv
    (fun y hy h => (band_signed_entry (he y hy h) (hc y hy) (hd y hy h) u).2)

end RemovableSingularityLean.Weights
