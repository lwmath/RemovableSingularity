/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandWeightLog
public import RemovableSingularityLean.Weights.BandPhiFormula
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module

/-!
# The exact recurrence on a moving chart

§6 before the geometric comparison of the pulled
back fields. The normal used by the count may differ in sign
from the chart normal at each center. No derivative of the
choice of sign occurs.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem band_weight_rec {S : Set E3} {W : E3 → ℝ} {p n : X → E3}
    {L J : ℝ} (hθ : 0 < θ) (hJ : 0 < J) (hk : Continuous k)
    (hs : Function.support k ⊆ Icc (-1) 1) (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {a : ℝ → X → ℝ} (hi : i ∈ s)
    (ha : Set.InjOn (fun y => a y x) s) (h0 : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hS : ∀ᶠ z in 𝓝 x, ∀ t, t ∈ bandAtoms S (p z) (n z) (bandLength L) ↔
      t ∈ s.image (fun y => a y z) ∧ |t| ≤ bandLength L)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < bandMass W (p z) (n z) (a y z))
    (hc : ∀ y ∈ s, ContinuousAt (a y) x) (hp : ∀ᶠ z in 𝓝 x, 0 < ‖p z‖)
    {V Y : ℝ → X →L[ℝ] ℝ} {R : X →L[ℝ] ℝ}
    (hr : HasFDerivAt (fun z => log ‖p z‖) R x)
    (hv : ∀ y ∈ s, HasFDerivAt (fun z => log (bandMass W (p z) (n z) (a y z))) (V y) x)
    (hy : ∀ y ∈ s, y ≠ i →
      HasFDerivAt (fun z => log (|a y z| * ‖p z‖)) (Y y) x)
    (hnorm : ∀ᶠ z in 𝓝 x, LocalGeometry.gapBaseNormal S (p z) (p z) = n z ∨
      LocalGeometry.gapBaseNormal S (p z) (p z) = -n z)
    {U : Set E3} {c : ℝ} (hz : 0 < countNormalizer U W (countPhi S W k θ L J) c) :
    let g := scaledKernel k L J
    let T := bandLength L
    let b := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (b y)
    let I := ∫ u, bandH g θ s b m T (fun y => V y - θ • R) u ∂biasMeasure
    let D := ∫ u, bandA g θ s i b m T Y u ∂biasMeasure
    let K := ∫ u, bandTerminal g θ s b m T u ∂biasMeasure
    let F := countWeight U W (countPhi S W k θ L J) c
    HasFDerivAt (fun z => log (F (p z)) - ((1-c)*θ) * log ‖p z‖)
      (V i - θ • R - c • I + (c*θ) • D + (c*θ*K) • R) x := by
  intro g T b m I D K F
  have hw : ∀ᶠ z in 𝓝 x, 0 < W (p z) := by
    filter_upwards [hm,h0] with z h h'
    simpa only [h',band_mass_zero] using h i hi
  have hv₀ : HasFDerivAt (fun z => log (W (p z))) (V i) x := by
    refine (hv i hi).congr_of_eventuallyEq ?_
    filter_upwards [h0] with z h
    rw [h,band_mass_zero]
  have hφ : HasFDerivAt (fun z => countPhi S W k θ L J (p z))
      (-I + θ • D - (1-K) • (θ • R)) x := by
    obtain ⟨_,_,he,_,hd⟩ := band_phi_formula hθ hJ hk hs hn hone hi ha h0 hS hm hc hp hr hv hy
    rw [he] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hS,hnorm] with z h h'
    have hf : (bandAtoms S (p z) (n z) T).Finite :=
      (s.image fun y => a y z).finite_toSet.subset fun t ht => ((h t).mp ht).1
    unfold countPhi
    rcases h' with he'|he'
    · rw [he']
    rw [he',band_phi_neg hf]
  have hd := (band_weight_log hz hw hv₀ hφ).sub (hr.const_mul ((1-c)*θ))
  convert hd using 1
  module

end RemovableSingularityLean.Weights
