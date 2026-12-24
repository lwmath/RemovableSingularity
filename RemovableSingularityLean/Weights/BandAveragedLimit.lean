/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBiasLimit
public import RemovableSingularityLean.Weights.BandDifferentialBound
import RemovableSingularityLean.Weights.BandBiasMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Continuity of the derivative after averaging

§6. For each nearby center the bound holds outside its
own null set. The limit uses the exceptional set of the base
point only.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] {x : X} {a m : ℝ → X → ℝ} {V D : ℝ → X → E}

theorem band_averaged_limit [CompleteSpace E] [FirstCountableTopology X]
    (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hi : i ∈ s)
    (ha : ∀ᶠ z in 𝓝 x, Set.InjOn (fun y => a y z) s) (h0 : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z) (hc : ∀ y ∈ s, ContinuousAt (a y) x)
    (hmc : ∀ y ∈ s, ContinuousAt (m y) x) (hv : ∀ y ∈ s, ContinuousAt (V y) x)
    (hd : ∀ y ∈ s, y ≠ i → ContinuousAt (D y) x) :
    ContinuousAt (fun z => ∫ u, bandDifferential k θ s i
      (fun y => a y z) (fun y => m y z) T (fun y => V y z) (fun y => D y z) u ∂biasMeasure) x := by
  let F := fun z => bandDifferential k θ s i (fun y => a y z) (fun y => m y z) T
    (fun y => V y z) (fun y => D y z)
  let f := fun y => ‖V y x‖ + θ * ‖D y x‖
  obtain ⟨w,_,hw⟩ := s.exists_max_image f ⟨i,hi⟩
  let C := f w + 1
  have hw' (y) (hy : y ∈ s) : ‖V y x‖ < C ∧ θ * ‖D y x‖ < C := by
    have hu : f y < C := (hw y hy).trans_lt (lt_add_one _)
    exact ⟨(le_add_of_nonneg_right (mul_nonneg hθ.le (norm_nonneg _))).trans_lt hu,
      (le_add_of_nonneg_left (norm_nonneg _)).trans_lt hu⟩
  have hV : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, ‖V y z‖ ≤ C :=
    (Finset.eventually_all _).mpr fun y hy =>
      (hv y hy).norm.eventually (Iic_mem_nhds (hw' y hy).1)
  have hD : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, y ≠ i → θ * ‖D y z‖ ≤ C := by
    refine (Finset.eventually_all _).mpr fun y hy => ?_
    by_cases h : y = i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact ((continuousAt_const.mul (hd y hy h).norm).eventually
      (Iic_mem_nhds (hw' y hy).2)).mono fun _ hz _ => hz
  have hbound : ∀ᶠ z in 𝓝 x, ∀ᵐ u ∂biasMeasure, ‖F z u‖ ≤ C := by
    filter_upwards [hV,hD,ha,h0,hm] with z hz hz' haz h0z hmz
    exact band_differential_bound hk hint hs hone hθ ht hn hmz hi haz h0z
      ((norm_nonneg _).trans (hw' i hi).1.le) hz hz'
  exact tendsto_integral_filter_of_dominated_convergence (F := F) (f := F x) (fun _ => C)
    (Eventually.of_forall fun z =>
      (band_bias_measurable hk hint θ s i _ _ T _ _).aestronglyMeasurable)
    hbound (integrable_const _) (band_bias_limit hk hint hs hone hθ ht hi ha.self_of_nhds
      h0 hm hc hmc hv hd)

end RemovableSingularityLean.Weights
