/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAveragedDerivative
public import RemovableSingularityLean.Weights.BandLabels
import RemovableSingularityLean.Weights.BandMotion
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The derivative of the normal count on a moving chart

§6. Physical height is absolute relative height
times radius. Its logarithmic derivative contributes Y minus R
to the entry. Here V still denotes the full log mass derivative.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem band_phi_deriv {S : Set E3} {W : E3 → ℝ} {p n : X → E3}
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
      HasFDerivAt (fun z => log (|a y z| * ‖p z‖)) (Y y) x) :
    let G := bandDifferential (scaledKernel k L J) θ s i (fun y => a y x)
      (fun y => bandMass W (p x) (n x) (a y x)) (bandLength L) V (fun y => Y y - R)
    Integrable G biasMeasure ∧
      HasFDerivAt (fun z => bandPhi S W k θ L J (p z) (n z)) (∫ u, G u ∂biasMeasure) x := by
  intro G
  let m := fun y z => bandMass W (p z) (n z) (a y z)
  have hd (y) (h : y ∈ s) (hne : y ≠ i) :
      HasFDerivAt (fun z => log |a y z|) (Y y - R) x := by
    have hne' : a y x ≠ 0 := fun h' => hne (ha h hi (h'.trans h0.self_of_nhds.symm))
    refine ((hy y h hne).sub hr).congr_of_eventuallyEq ?_
    filter_upwards [hp,(hc y h).eventually_ne hne'] with z hz hz'
    simp only [Pi.sub_apply,log_mul (abs_ne_zero.mpr hz') hz.ne',add_sub_cancel_right]
  obtain ⟨hG,hh⟩ := band_averaged_deriv hθ (show 0 < bandLength L from exp_pos _)
    (continuous_scaledKernel hk L J) (scaledKernel_support hs hJ L) (scaledKernel_nonneg hn hJ L)
    ((integral_scaledKernel hJ k L).trans hone) hi ha h0 hm hc hv (D := fun y => Y y - R) hd
  refine ⟨hG,?_⟩
  obtain ⟨_,_,hb⟩ := band_motion hθ hi ha h0 hc (m := m)
    (fun y h => (hv y h).differentiableAt) (fun y h h' => (hd y h h').differentiableAt)
  refine (hh.const_add (L + θ * log (bandLength L))).congr_of_eventuallyEq ?_
  filter_upwards [hb,hS] with z hz hsz
  exact band_phi_labels hz.1 hsz W k θ J

end RemovableSingularityLean.Weights
