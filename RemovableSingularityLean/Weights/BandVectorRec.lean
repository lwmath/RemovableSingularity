/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRaiseRec
public import RemovableSingularityLean.Weights.BandWeightRec

/-!
# Vector recurrence with the actual scaled kernel

§6. The equality precedes the comparison of the
hit derivatives with tangent projection.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}

theorem band_vector_rec (hs : embedded_surface S) (hpx : p x = x)
    (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S) (he : ∀ᶠ z in 𝓝[S] x, p z = z)
    (hd : HasFDerivAt p (svProj (gapBaseNormal S x x)) x)
    (hθ : 0 < θ) (hJ : 0 < J) (hk : Continuous k)
    (hsupp : Function.support k ⊆ Icc (-1) 1) (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (hi : 0 ∈ s) (ha : Set.InjOn (fun y => a y x) s) (h0 : ∀ᶠ z in 𝓝 x, a 0 z = 0)
    (hS : ∀ᶠ z in 𝓝 x, ∀ t, t ∈ bandAtoms S (p z) (n z) (bandLength L) ↔
      t ∈ s.image (fun y => a y z) ∧ |t| ≤ bandLength L)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < bandMass W (p z) (n z) (a y z))
    (hc : ∀ y ∈ s, ContinuousAt (a y) x) (hp : ∀ᶠ z in 𝓝 x, 0 < ‖p z‖)
    {V Y : ℝ → Form} {R : Form}
    (hr : HasFDerivAt (fun z => log ‖p z‖) R x)
    (hv : ∀ y ∈ s, HasFDerivAt (fun z => log (bandMass W (p z) (n z) (a y z))) (V y) x)
    (hy : ∀ y ∈ s, y ≠ 0 →
      HasFDerivAt (fun z => log (|a y z| * ‖p z‖)) (Y y) x)
    (hnorm : ∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z)
    (hz : 0 < countNormalizer U W (countPhi S W k θ L J) c) :
    let g := scaledKernel k L J
    let T := bandLength L
    let b := fun y => a y x
    let m := fun y => bandMass W (p x) (n x) (b y)
    let F := countWeight U W (countPhi S W k θ L J) c
    let I := ∫ u, bandH g θ s b m T (fun y => bandRaise x (V y) - θ • bandR S x) u ∂biasMeasure
    let D := ∫ u, bandA g θ s 0 b m T (fun y => bandRaise x (Y y)) u ∂biasMeasure
    let K := ∫ u, bandTerminal g θ s b m T u ∂biasMeasure
    bandZ S F ((1-c)*θ) x = bandZ S W θ x - c • I + (c*θ) • D + (c*θ*K) • bandR S x := by
  intro g T b m F I D K
  have hg := continuous_scaledKernel hk L J
  have hg' := scaledKernel_support hsupp hJ L
  have hint : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hg')
  have hv₀ : HasFDerivAt (fun z => log (W (p z))) (V 0) x := by
    refine (hv 0 hi).congr_of_eventuallyEq ?_
    filter_upwards [h0] with z h
    rw [h,band_mass_zero]
  have hh := band_weight_rec hθ hJ hk hsupp hn hone hi ha h0 hS hm hc hp hr hv hy hnorm hz
  exact band_raise_rec hs hpx hmem he hd hg hint (fun _ h => (hg' h).2)
    ((integral_scaledKernel hJ k L).trans hone) hθ (show 0 < T from exp_pos _)
    (scaledKernel_nonneg hn hJ L) hm.self_of_nhds hi ha h0.self_of_nhds
    (V := V) (Y := Y) hr hv₀ hh

end RemovableSingularityLean.Weights
