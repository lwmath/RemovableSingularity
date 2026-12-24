/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAveragedCoefficients
public import RemovableSingularityLean.Weights.BandSubtract
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Module

/-!
# Separating the radial terms in the derivative

§6. The common vector R contributes through both
the interior and the boundary. Their sum retains the terminal
deficit that appears in the next recurrence.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : ℝ → ℝ} {a : ℝ → ℝ}

theorem band_radial_deriv [CompleteSpace E] (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s)
    (ha : Set.InjOn a s) (h0 : a i = 0)
    (V Y : ℝ → E) (R : E) :
    let H := ∫ u, bandH k θ s a m T (fun _ => (1:ℝ)) u ∂biasMeasure
    let A := ∫ u, bandA k θ s i a m T (fun _ => (1:ℝ)) u ∂biasMeasure
    (∫ u, bandDifferential k θ s i a m T V (fun y => Y y - R) u ∂biasMeasure) =
      -(∫ u, bandH k θ s a m T (fun y => V y - θ • R) u ∂biasMeasure) +
      θ • (∫ u, bandA k θ s i a m T Y u ∂biasMeasure) - (H + A) • (θ • R) := by
  intro H A
  let I := bandH k θ s a m T (fun y => V y - θ • R)
  let J := bandA k θ s i a m T Y
  let F := bandH k θ s a m T (fun _ => (1:ℝ))
  let G := bandA k θ s i a m T (fun _ => (1:ℝ))
  have hI : Integrable I biasMeasure :=
    (band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 _).1
  have hJ : Integrable J biasMeasure :=
    (band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 _).2
  obtain ⟨hF,hG⟩ := band_coeff_integrable hk hint hs hone hθ ht hn hm hi ha h0 (fun _ => (1:ℝ))
  have hsum : Integrable (fun u => F u + G u) biasMeasure := hF.add hG
  have he (u) : bandDifferential k θ s i a m T V (fun y => Y y - R) u =
      -I u + θ • J u - (F u + G u) • (θ • R) := by
    have hr : entryTime 0 (a i) u = 0 := by rw [h0,entryTime_self]
    dsimp only [bandDifferential,I,J,F,G,bandH,bandA]
    rw [band_boundary_sub,band_interior_sub hk hint hs hone hθ ht hm hi
      (r := fun y => entryTime 0 (a y) u) hr]
    module
  have hj : Integrable (fun u => θ • J u) biasMeasure := hJ.smul θ
  have hi' : Integrable (fun u => -I u) biasMeasure := hI.neg
  have hh : Integrable (fun u => -I u + θ • J u) biasMeasure := hi'.add hj
  simp_rw [he]
  rw [integral_sub hh (hsum.smul_const _),integral_add hi' hj,integral_neg,integral_smul,
    integral_smul_const,integral_add hF hG]

end RemovableSingularityLean.Weights
