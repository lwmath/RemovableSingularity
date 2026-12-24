/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHit
public import RemovableSingularityLean.Weights.BandChartFamily

/-!
# Local coordinates for the surface recurrence

§6. Pick one retraction and one finite list for all
positive regular weights on the preceding band.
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

@[expose] def bandFrame (S : Set E3) (M : ℝ) (δ : ℕ → ℝ)
    (i : ℕ) (x : E3) (p n : E3 → E3) (s : Finset ℝ) (a : ℝ → E3 → ℝ) : Prop :=
  let T := bandLength (δ (i+1)*M)
  p x = x ∧ ContDiffAt ℝ 1 p x ∧ (∀ᶠ z in 𝓝 x, p z ∈ S) ∧
  (∀ᶠ z in 𝓝[S] x, p z = z) ∧ HasFDerivAt p (svProj (gapBaseNormal S x x)) x ∧
  ContDiffAt ℝ 1 n x ∧ (∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
    gapBaseNormal S (p z) (p z) = -n z) ∧
  0 ∈ s ∧ (∀ t, t ∈ s ↔ t ∈ bandAtoms S (p x) (n x) T) ∧
  (∀ y ∈ s, a y x = y) ∧ (∀ᶠ z in 𝓝 x, a 0 z = 0) ∧
   (∀ y ∈ s, ContDiffAt ℝ 1 (a y) x ∧
      ContDiffAt ℝ 1 (bandHit p n a y) x ∧
      (∀ᶠ z in 𝓝 x, bandHit p n a y z ∈ S) ∧
      bandHit p n a y x ∈ countDomain S M δ i) ∧
  ∀ᶠ z in 𝓝 x, ∀ t, t ∈ bandAtoms S (p z) (n z) T ↔
    t ∈ s.image (fun y => a y z) ∧ |t| ≤ T

theorem band_frame (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∃ p n s a, bandFrame S M δ i x p n s a := by
  filter_upwards [band_chart_family E3 hs hp h hd hstep N] with M hf
  intro i hi x hx
  obtain ⟨p,hpx,hc,hm,he,hdp⟩ := band_retract hs hx.1.1 hx.1.2.1
  obtain ⟨n,s,a,H⟩ := hf i hi p x hc hm (by rw [hpx]; exact hx)
  exact ⟨p,n,s,a,hpx,hc,hm,he,hdp,H⟩

end RemovableSingularityLean.Weights
