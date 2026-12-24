/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphEndpoint
public import RemovableSingularityLean.Weights.BandGraphComp
public import RemovableSingularityLean.Weights.BandGraphRaise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint estimates on a single upper graph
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

theorem band_graph_changes (hs : embedded_surface S) {γ K L ℓ : ℝ} {y : E3} {w : Plane}
    (hb : 0 < b) (hcap : cappedRadius S (‖x‖ / 100) x = 16384 * b)
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hℓ : 0 < ℓ) (h₁ : ℓ ≤ 1) (hxy : ‖x - y‖ ≤ ℓ * ‖x‖)
    (hzw : dist z w ≤ 16384*ℓ) (he : ‖e‖ = 1)
    (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu : tubeWallUnit S c e b j u) (hv : tubeWallUnit S c e b j v)
    (hd : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1/32 ∧ ‖fderiv ℝ v z‖ ≤ 1/12)
    (hz : z ∈ D) (hw : w ∈ D)
    (hx : c + b • (j z + u z • e) = x) (hy : c + b • (j w + u w • e) = y)
    {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p q n : E3 → E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : bandPathFrame S M δ i x p n s a) (hg : bandPathFrame S M δ i y q n s a)
    {k : ℝ} (hk : k ∈ s)
    (hax : bandPoint x (n x) (a k x) ∈ (fun r => c + b • (j r + v r • e)) '' ball 0 1)
    (hay : bandPoint y (n y) (a k y) ∈ (fun r => c + b • (j r + v r • e)) '' ball 0 1)
    (hc : ∀ r ∈ D, DifferentiableAt ℝ H r)
    (hl : ∀ r ∈ D, let g := c + b • (j r + u r • e)
      let N := normalize (e - j (gradient u r))
      0 < H r ∧ (N = gapBaseNormal S g g ∨ N = -gapBaseNormal S g g) ∧
        g + (b * H r) • N ∈ (fun y => c + b • (j y + v y • e)) '' ball 0 1)
    (hlog : nhBound D γ L (fun r => (H r)⁻¹ • fderiv ℝ H r)) :
    let F := fun r => H r • normalize (e - j (gradient u r))
    let P := svProj (gapBaseNormal S x x)
    let Q := svProj (gapBaseNormal S y y)
    let f := fun t => bandHit t (n ∘ t) (fun l => a l ∘ t) k
    (∀ r ∈ D, DifferentiableAt ℝ F r) → nhBound D γ K (fderiv ℝ F) →
    ‖P‖ ≤ 1 → ‖Q‖ ≤ 1 → ‖P-Q‖ ≤ 4*ℓ →
    ‖fderiv ℝ (f p) x - fderiv ℝ (f q) y‖ ≤ (4+K*(16384^γ+4))*ℓ^γ ∧
    relativeCurvatureRadius S x * ‖bandPatchY p a x k - bandPatchY q a y k‖ ≤
      16384*L*(16384^γ+5)*ℓ^γ := by
  intro F P Q f hF hFD hp hq hdif
  obtain ⟨hfx,hYx⟩ := band_graph_endpoint hs hb he hj hu hv hd hz hx hf hk hax
    (hc _ hz) (hF _ hz) hl
  obtain ⟨hfy,hYy⟩ := band_graph_endpoint hs hb he hj hu hv hd hw hy hg hk hay
    (hc _ hw) (hF _ hw) hl
  constructor
  · have H' := (band_graph_comp j hFD hz hw hγ hℓ h₁ hzw hp hq hdif).2
    unfold f
    rw [hfx,hfy,add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hdif.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hℓ h₁ hγ.2.le)
      (by norm_num))) H')
  rw [hYx,hYy]
  obtain ⟨h₀,hΔ⟩ := band_graph_comp j hlog hz hw hγ hℓ h₁ hzw hp hq hdif
  exact band_graph_raise hf.1.1.2.1 hb hcap hγ.2.le hℓ h₁ hxy h₀ hΔ


end RemovableSingularityLean.Weights
