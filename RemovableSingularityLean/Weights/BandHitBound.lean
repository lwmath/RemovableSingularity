/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandProjection
import RemovableSingularityLean.OneSidedCurvature.TubeShapeNorm
import RemovableSingularityLean.LocalGeometry.TangentNormal

/-!
# Uniform bound for all raised hit derivatives

§6. Compare each hit with its tangent projection
to accuracy one, and use the factor two radius comparison. This
also bounds the derivative at the central hit.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter LocalGeometry OneSidedCurvature

theorem band_hit_bound {S : Set E3} (hS : embedded_surface S) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      ∀ (W : E3 → ℝ) (θ : ℝ), |θ| ≤ 1 →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ y ∈ s, relativeCurvatureRadius S x *
        ‖bandRaise x (bandHitForm S W (bandHit p n a y) x) - θ • bandR S x‖ ≤ 2 * B + 1 := by
  filter_upwards [band_projection hS h hd N hB zero_lt_one, band_hit_radius hS h hd N]
    with M hm hr
  intro i hi x hx p n s a hf W θ hθ hb y hy
  have he := hm i hi x hx p n s a hf W θ hθ hb y hy
  have hratio := hr i hi x hx p n s a hf y hy
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hreg, _⟩ := hf
  let z := bandHit p n a y x
  let Z := svProj (gapBaseNormal S x x) (bandZ S W θ z)
  have hz : z ∈ countDomain S M δ i := (hreg y hy).2.2.2
  have hd₀ : 0 ≤ relativeCurvatureRadius S x :=
    div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have hZ : relativeCurvatureRadius S x * ‖Z‖ ≤ 2 * B := by
    refine (mul_le_mul_of_nonneg_left (tube_proj_le (norm_gapBaseNormal hS hx.1.1) _) hd₀).trans ?_
    refine (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z hz) zero_le_two
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ Z) hd₀).trans ?_
  rw [mul_add, add_comm (2 * B)]
  exact add_le_add he hZ

end RemovableSingularityLean.Weights
