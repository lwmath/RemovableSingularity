/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRaise
public import RemovableSingularityLean.Weights.BandMap
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The recurrence in scaled surface vectors

§6. Convert the chart differential
into the actual difference of scaled surface gradients. The
interior term still uses the differentials of the moving hits.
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

theorem band_raise_rec (hs : embedded_surface S) (hpx : p x = x)
    (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S) (he : ∀ᶠ z in 𝓝[S] x, p z = z)
    (hd : HasFDerivAt p (svProj (gapBaseNormal S x x)) x)
    {b m : ℝ → ℝ} {B T : ℝ} (hk : Continuous k) (hint : Integrable k)
    (hsupp : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : 0 ∈ s)
    (ha : Set.InjOn b s) (h0 : b 0 = 0)
    {F : E3 → ℝ} {V Y : ℝ → Form} {R : Form}
    (hr : HasFDerivAt (fun z => log ‖p z‖) R x)
    (hv : HasFDerivAt (fun z => log (W (p z))) (V 0) x)
    (hf : HasFDerivAt (fun z => log (F (p z)) - ((1-c)*θ) * log ‖p z‖)
      (V 0 - θ • R - c • (∫ u, bandH k θ s b m T (fun y => V y - θ • R) u ∂biasMeasure) +
        (c*θ) • (∫ u, bandA k θ s 0 b m T Y u ∂biasMeasure) +
        (c*θ*(∫ u, bandTerminal k θ s b m T u ∂biasMeasure)) • R) x) :
    bandZ S F ((1-c)*θ) x = bandZ S W θ x -
      c • (∫ u, bandH k θ s b m T (fun y => bandRaise x (V y) - θ • bandR S x) u ∂biasMeasure) +
      (c*θ) • (∫ u, bandA k θ s 0 b m T (fun y => bandRaise x (Y y)) u ∂biasMeasure) +
      (c*θ*(∫ u, bandTerminal k θ s b m T u ∂biasMeasure)) • bandR S x := by
  have hw := band_raise_surface hs hpx hmem he hd (f := fun z => log (W z)) hv
  have hr' : bandRaise x R = bandR S x :=
    band_raise_surface hs hpx hmem he hd (f := fun z => log ‖z‖) hr
  have h := band_raise_surface hs hpx hmem he hd (f := fun z => log (F z))
    ((hf.add (hr.const_mul ((1-c)*θ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))
  have hH := (band_map hk hint hsupp hone hθ ht hn hm hi ha h0
    (bandRaise x) (fun y => V y - θ • R)).1
  have hA := (band_map hk hint hsupp hone hθ ht hn hm hi ha h0 (bandRaise x) Y).2
  simp only [map_sub,map_smul,hr'] at hH
  unfold bandZ
  rw [← h,map_add,map_add,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,
    map_smul,hH,hA,hw,hr',add_sub_cancel_right]

end RemovableSingularityLean.Weights
