/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRadialDerivative
public import RemovableSingularityLean.Weights.BandPhiDerivative

/-!
# The count formula with the radial correction

§6 on a moving chart with the listed hits.
V is the full log mass derivative, so the interior term
acts on V minus θ R.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem band_phi_formula {S : Set E3} {W : E3 → ℝ} {p n : X → E3}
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
    let g := scaledKernel k L J
    let T := bandLength L
    let b := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (b y)
    let I := ∫ u, bandH g θ s b m T (fun y => V y - θ • R) u ∂biasMeasure
    let D := ∫ u, bandA g θ s i b m T Y u ∂biasMeasure
    let K := ∫ u, bandTerminal g θ s b m T u ∂biasMeasure
    let H := ∫ u, bandH g θ s b m T (fun _ => (1:ℝ)) u ∂biasMeasure
    let A := ∫ u, bandA g θ s i b m T (fun _ => (1:ℝ)) u ∂biasMeasure
    0 ≤ H ∧ 0 ≤ A ∧ H + A = 1 - K ∧ H + A ≤ 1 ∧
      HasFDerivAt (fun z => bandPhi S W k θ L J (p z) (n z))
        (-I + θ • D - (H + A) • (θ • R)) x := by
  intro g T b m I D K H A
  have hg := continuous_scaledKernel hk L J
  have hg' := scaledKernel_support hs hJ L
  have hg'' : Function.support g ⊆ Iic (L+J) := fun _ h => (hg' h).2
  have hint : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hg')
  have hg₁ := (integral_scaledKernel hJ k L).trans hone
  have hg₀ := scaledKernel_nonneg hn hJ L
  have ht : 0 < T := exp_pos _
  obtain ⟨_,hH,hA,he,hb⟩ := band_averaged_coefficients hg hint hg'' hg₁ hθ ht hg₀
    hm.self_of_nhds hi ha h0.self_of_nhds
  refine ⟨hH,hA,he,hb,?_⟩
  have hh := (band_phi_deriv hθ hJ hk hs hn hone hi ha h0 hS hm hc hp hr hv hy).2
  have hrad := band_radial_deriv hg hint hg'' hg₁ hθ ht hg₀
    hm.self_of_nhds hi ha h0.self_of_nhds V Y R
  exact hrad ▸ hh

end RemovableSingularityLean.Weights
