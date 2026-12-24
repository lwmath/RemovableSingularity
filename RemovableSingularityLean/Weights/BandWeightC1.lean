/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAveragedC1
public import RemovableSingularityLean.Weights.BandWeightLog
public import RemovableSingularityLean.Weights.BandLabels
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuous differentiability of the actual normalized count

§6. Given moving hits and positive
previous weights on them, the count and the normalized weight
are C¹ on the chart. The chosen normal can change sign.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval ContDiff

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem band_weight_c1 {S : Set E3} {W : E3 → ℝ} {p n : X → E3}
    {L J : ℝ} (hθ : 0 < θ) (hJ : 0 < J) (hk : Continuous k)
    (hs : Function.support k ⊆ Icc (-1) 1) (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {a : ℝ → X → ℝ} (hi : i ∈ s)
    (ha : Set.InjOn (fun y => a y x) s) (h0 : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hS : ∀ᶠ z in 𝓝 x, ∀ t, t ∈ bandAtoms S (p z) (n z) (bandLength L) ↔
      t ∈ s.image (fun y => a y z) ∧ |t| ≤ bandLength L)
    (hm : ∀ y ∈ s, 0 < bandMass W (p x) (n x) (a y x))
    (hc : ∀ y ∈ s, ContDiffAt ℝ 1 (a y) x)
    (hmc : ∀ y ∈ s, ContDiffAt ℝ 1 (fun z => bandMass W (p z) (n z) (a y z)) x)
    (hnorm : ∀ᶠ z in 𝓝 x, LocalGeometry.gapBaseNormal S (p z) (p z) = n z ∨
      LocalGeometry.gapBaseNormal S (p z) (p z) = -n z)
    (U : Set E3) (c : ℝ) :
    let Φ := countPhi S W k θ L J
    ContDiffAt ℝ 1 (fun z => Φ (p z)) x ∧
      ContDiffAt ℝ 1 (fun z => countWeight U W Φ c (p z)) x := by
  intro Φ
  let m := fun y z => bandMass W (p z) (n z) (a y z)
  have hw : ContDiffAt ℝ 1 (fun z => W (p z)) x := by
    refine (hmc i hi).congr_of_eventuallyEq ?_
    filter_upwards [h0] with z h
    rw [h,band_mass_zero]
  have hφ : ContDiffAt ℝ 1 (fun z => Φ (p z)) x := by
    obtain ⟨hb,hf⟩ := band_averaged_c1 hθ (show 0 < bandLength L from exp_pos _)
      (continuous_scaledKernel hk L J) (scaledKernel_support hs hJ L) (scaledKernel_nonneg hn hJ L)
      ((integral_scaledKernel hJ k L).trans hone) hi ha h0 (m := m) hm hc hmc
    refine ((contDiffAt_const (c := L + θ * log (bandLength L))).add hf).congr_of_eventuallyEq ?_
    filter_upwards [hb,hS,hnorm] with z hz h h'
    have hf' : (bandAtoms S (p z) (n z) (bandLength L)).Finite :=
      (s.image fun y => a y z).finite_toSet.subset fun t ht => ((h t).mp ht).1
    have he : Φ (p z) = bandPhi S W k θ L J (p z) (n z) := by
      unfold Φ countPhi
      rcases h' with he'|he'
      · rw [he']
      rw [he',band_phi_neg hf']
    exact he.trans (band_phi_labels hz h W k θ J)
  exact ⟨hφ,(contDiffAt_const (c := countNormalizer U W Φ c)).mul
    (hw.mul ((contDiffAt_const (c := c)).mul hφ).exp)⟩

end RemovableSingularityLean.Weights
