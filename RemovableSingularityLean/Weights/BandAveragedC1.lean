/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAveragedLimit
public import RemovableSingularityLean.Weights.BandAveragedDerivative
import RemovableSingularityLean.Weights.BandMotion
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuous differentiability of the averaged count

§6. Require positive masses and distinct signed heights
only at the base point. The center stays at zero locally.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval ContDiff

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {a m : ℝ → X → ℝ}

theorem band_averaged_c1 {L J : ℝ} (hθ : 0 < θ) (ht : 0 < T)
    (hk : Continuous k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hi : i ∈ s)
    (ha : Set.InjOn (fun y => a y x) s) (h0 : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hm : ∀ y ∈ s, 0 < m y x) (hc : ∀ y ∈ s, ContDiffAt ℝ 1 (a y) x)
    (hmc : ∀ y ∈ s, ContDiffAt ℝ 1 (m y) x) :
    (∀ᶠ z in 𝓝 x, Set.InjOn (fun y => a y z) s) ∧
    ContDiffAt ℝ 1 (fun z => ∫ u, bandRunning k θ s
      (fun y => entryTime 0 (a y z) u) (fun y => m y z) T ∂biasMeasure) x := by
  let V := fun y => fderiv ℝ (fun z => log (m y z))
  let D := fun y => fderiv ℝ (fun z => log |a y z|)
  let G := fun z => ∫ u, bandDifferential k θ s i (fun y => a y z)
    (fun y => m y z) T (fun y => V y z) (fun y => D y z) u ∂biasMeasure
  have hint : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have he (y) (hy : y ∈ s) (hne : y ≠ i) : a y x ≠ 0 :=
    fun h => hne (ha hy hi (h.trans h0.self_of_nhds.symm))
  obtain ⟨_,_,hb⟩ := band_motion hθ hi ha h0 (fun y h => (hc y h).continuousAt) (m := m)
    (fun y h => ((hmc y h).log (hm y h).ne').differentiableAt one_ne_zero)
    (fun y h h' => (((hc y h).abs (he y h h')).log
      (abs_ne_zero.mpr (he y h h'))).differentiableAt one_ne_zero)
  have hinj := hb.mono fun _ hz => hz.1
  have hm' : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z :=
    (Finset.eventually_all _).mpr fun y h =>
      (hmc y h).continuousAt.eventually (Ioi_mem_nhds (hm y h))
  have h₁ : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, ContDiffAt ℝ 1 (a y) z ∧ ContDiffAt ℝ 1 (m y) z :=
    (Finset.eventually_all _).mpr fun y h =>
      ((hc y h).eventually (by simp)).and ((hmc y h).eventually (by simp))
  refine ⟨hinj,contDiffAt_one_iff.mpr ⟨G,?_,?_,?_,?_⟩⟩
  · exact {z | (∀ᶠ w in 𝓝 z, Set.InjOn (fun y => a y w) s) ∧
      (∀ᶠ w in 𝓝 z, a i w = 0) ∧ (∀ᶠ w in 𝓝 z, ∀ y ∈ s, 0 < m y w) ∧
      ∀ y ∈ s, ContDiffAt ℝ 1 (a y) z ∧ ContDiffAt ℝ 1 (m y) z}
  · exact (eventually_eventually_nhds.mpr hinj).and ((eventually_eventually_nhds.mpr h0).and
      ((eventually_eventually_nhds.mpr hm').and h₁))
  all_goals
    rintro z ⟨hz,hz₀,hzm,hzc⟩
    have hc' (y) (h : y ∈ s) := (hzc y h).1.continuousAt
    have hv (y) (h : y ∈ s) := (hzc y h).2.log (hzm.self_of_nhds y h).ne'
    have hd (y) (h : y ∈ s) (h' : y ≠ i) :
        ContDiffAt ℝ 1 (fun w => log |a y w|) z := by
      have hh : a y z ≠ 0 := fun e => h' (hz.self_of_nhds h hi (e.trans hz₀.self_of_nhds.symm))
      exact ((hzc y h).1.abs hh).log (abs_ne_zero.mpr hh)
  · exact (band_averaged_limit hk hint (fun _ h => (hs h).2) hone hθ ht hn hi hz hz₀ hzm
      hc' (fun y h => (hzc y h).2.continuousAt) (V := V) (D := D)
      (fun y h => (hv y h).continuousAt_fderiv one_ne_zero)
      (fun y h h' => (hd y h h').continuousAt_fderiv one_ne_zero)).continuousWithinAt
  exact (band_averaged_deriv hθ ht hk hs hn hone hi hz.self_of_nhds hz₀ hzm hc'
    (V := fun y => V y z) (D := fun y => D y z)
    (fun y h => ((hv y h).differentiableAt one_ne_zero).hasFDerivAt)
    (fun y h h' => ((hd y h h').differentiableAt one_ne_zero).hasFDerivAt)).2

end RemovableSingularityLean.Weights
