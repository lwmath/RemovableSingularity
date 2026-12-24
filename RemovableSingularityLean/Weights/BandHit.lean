/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandVectorRec
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic mass derivatives on the moving intersection family

§6. The input gradient at each hit is evaluated against
the full differential of that hit, before any small-error estimate.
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

@[expose] noncomputable def bandHit (p n : E3 → E3) (a : ℝ → E3 → ℝ)
    (y : ℝ) (z : E3) : E3 := bandPoint (p z) (n z) (a y z)

@[expose] noncomputable def bandHitForm (S : Set E3) (W : E3 → ℝ)
    (f : E3 → E3) (x : E3) : Form :=
  (innerSL ℝ (gapBaseGradient S (fun z => log (W z)) (f x))).comp (fderiv ℝ f x)

@[expose] noncomputable def bandHeightForm (p : E3 → E3) (a : ℝ → E3 → ℝ)
    (x : E3) (y : ℝ) : Form :=
  fderiv ℝ (fun z => log (|a y z| * ‖p z‖)) x

theorem band_hit_deriv {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} (hs : embedded_surface S)
    (hc : ∀ y ∈ s, ContDiffAt ℝ 1 (a y) x ∧
      ContDiffAt ℝ 1 (bandHit p n a y) x ∧
      (∀ᶠ z in 𝓝 x, bandHit p n a y z ∈ S) ∧
      bandHit p n a y x ∈ countDomain S M δ i)
    (hw : ∀ y ∈ countDomain S M δ i, 0 < W y)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) :
    (∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < bandMass W (p z) (n z) (a y z)) ∧
      ∀ y ∈ s, HasFDerivAt (fun z => log (bandMass W (p z) (n z) (a y z)))
        (bandHitForm S W (bandHit p n a y) x) x := by
  constructor
  · refine (Finset.eventually_all _).mpr ?_
    intro y hy
    obtain ⟨_,hf,hm,hu⟩ := hc y hy
    exact (hreg _ _ hf hm hu).continuousAt.eventually (lt_mem_nhds (hw _ hu))
  intro y hy
  obtain ⟨_,hf,hm,hu⟩ := hc y hy
  have hd := band_regular_within hs hu.1.1 hu.1.2.1 hreg hu
  exact band_pullback hs (hf.differentiableAt one_ne_zero) hm (hd.log (hw _ hu).ne')

end RemovableSingularityLean.Weights
