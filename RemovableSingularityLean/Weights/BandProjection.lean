/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHitError
public import RemovableSingularityLean.Weights.BandHitDifferential
public import RemovableSingularityLean.Weights.BandHitRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform projected gradient error

§6. With a fixed preceding bound on d times the norm of Z,
one threshold works for all weights satisfying that bound and all
exponents of absolute value at most one. For positive regular weights,
BandSurfaceRec identifies the first term with the actual derivative.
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

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : E3 → ℝ}

theorem band_projection (hs : embedded_surface S) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) {B : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a →
      ∀ (W : E3 → ℝ) (θ : ℝ), |θ| ≤ 1 →
      (∀ z ∈ countDomain S M δ i, relativeCurvatureRadius S z * ‖bandZ S W θ z‖ ≤ B) →
      ∀ y ∈ s,
        let f := bandHit p n a y
        relativeCurvatureRadius S x * ‖bandRaise x (bandHitForm S W f x) - θ • bandR S x -
          svProj (gapBaseNormal S x x) (bandZ S W θ (f x))‖ ≤ ε := by
  let η := min (1/2) (ε / (8 * B + 10))
  have hη : 0 < η := by unfold η; positivity
  have hc : η * (8 * B + 10) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 8 * B + 10)).mp (min_le_right _ _)
  filter_upwards [band_hit_differential hs h hd N hη,band_hit_radius hs h hd N] with M hm hr
  intro i hi x hx p n s a hf W θ hθ hb y hy f
  obtain ⟨hdist,hQ⟩ := hm i hi x hx p n s a hf y hy
  have hratio := hr i hi x hx p n s a hf y hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hreg,_⟩ := hf
  obtain ⟨_,hcf,hmem,hprior⟩ := hreg y hy
  have h₀ : 0 < ‖x‖ := hx.1.2.1
  have herr := band_hit_error hs hx.1.1 h₀ hprior.1.2.1 (hcf.differentiableAt one_ne_zero)
    hmem hη (min_le_left _ _) hdist hQ W θ
  let d := relativeCurvatureRadius S x
  have hd₀ : 0 < d := div_pos (cappedRadius_pos hs (by positivity) hx.1.1) h₀
  have hd₁ : d ≤ 1 := (div_le_iff₀ h₀).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [h₀]))
  have hZ : d * ‖bandZ S W θ (f x)‖ ≤ 2 * B := by
    refine (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ hprior) zero_le_two
  refine (mul_le_mul_of_nonneg_left herr hd₀.le).trans ?_
  calc
    _ = 4 * η * (d * ‖bandZ S W θ (f x)‖) + (d * |θ|) * (10 * η) := by dsimp only [d,f]; ring
    _ ≤ 4 * η * (2 * B) + 1 * (10 * η) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hZ (by positivity))
        (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hd₁).trans hθ) (by positivity))
    _ = η * (8 * B + 10) := by ring
    _ ≤ ε := hc

end RemovableSingularityLean.Weights
