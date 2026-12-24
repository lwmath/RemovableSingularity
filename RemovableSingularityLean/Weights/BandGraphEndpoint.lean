/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphForms
import Mathlib.Tactic.Positivity

/-!
# The derivative and logarithmic height form of a common label
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

theorem band_graph_endpoint (hs : embedded_surface S) (hb : 0 < b) (he : ‖e‖ = 1)
    (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu : tubeWallUnit S c e b j u) (hv : tubeWallUnit S c e b j v)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1/32 ∧ ‖fderiv ℝ v z‖ ≤ 1/12)
    (hz : z ∈ D) (hx : c + b • (j z + u z • e) = x)
    {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : bandPathFrame S M δ i x p n s a) {k : ℝ} (hk : k ∈ s)
    (hy : bandPoint x (n x) (a k x) ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1)
    (hc : DifferentiableAt ℝ H z)
    (hc' : DifferentiableAt ℝ (fun w => H w • normalize (e - j (gradient u w))) z)
    (hl : ∀ w ∈ D, let g := c + b • (j w + u w • e)
      let N := normalize (e - j (gradient u w))
      0 < H w ∧ (N = gapBaseNormal S g g ∨ N = -gapBaseNormal S g g) ∧
        g + (b * H w) • N ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1) :
    let P := svProj (gapBaseNormal S x x)
    let Q := j.toContinuousLinearMap.adjoint.comp P
    let F := fun w => H w • normalize (e - j (gradient u w))
    let f := bandHit p (n ∘ p) (fun l => a l ∘ p) k
    fderiv ℝ f x = P + (fderiv ℝ F z).comp Q ∧
    bandPatchY p a x k = bandRaise x (b⁻¹ • (((H z)⁻¹ • fderiv ℝ H z).comp Q)) := by
  intro P Q F f
  obtain ⟨hq,hD,heq⟩ := band_graph_germ hs hb he hj hu hv hd hz hx hf hk hy hl
  have H' := band_graph_forms (f := f) (a := a k ∘ p) hb (hl z hz).1 hc hc'
    hf.2.2.2.2.2.2.2 hq hD (by
      filter_upwards [heq] with y hy'
      refine ⟨?_,hy'.2⟩
      unfold f
      rw [hy'.1,mul_smul])
  exact ⟨H'.1,congrArg (bandRaise x) H'.2⟩


end RemovableSingularityLean.Weights
