/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLiftSpeeds
import RemovableSingularityLean.Weights.BandRadialProjection
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Tactic.Positivity

/-!
# The gradient increment from the length of a lift

§6. The path speed is measured in radial units. The two
logarithmic speed bounds follow from the scaled gradient bounds
on the common family. No bound depends on the number of labels.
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
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_lift_rec (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S U : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
      {θ c J ℓ B ρ : ℝ} {s : Finset ℝ} {X : ℝ → E3} {p : ℝ → E3 → E3}
      {n : E3 → E3} {a : ℝ → E3 → ℝ}, embedded_surface S →
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular E3 S (countDomain S M δ i) W →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 ≤ c →
      let L := δ (i+1)*M
      let Φ := countPhi S W k θ L J
      let V := fun t => bandPatchV S W θ (p t) n a (X t)
      let Y := fun t => bandPatchY (p t) a (X t)
      let R := fun t => bandR S (X t)
      0 < countNormalizer U W Φ c →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) →
      DifferentiableOn ℝ X I → 0 ≤ ℓ → (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * ‖X t‖) →
      1 ≤ B → (∀ t ∈ I, ∀ j ∈ s, ‖V t j‖ ≤ B) →
      (∀ t ∈ I, ∀ j ∈ s, j ≠ 0 → ‖Y t j‖ ≤ B) → 0 ≤ ρ → (∀ j ∈ s, ‖V 0 j - V 1 j‖ ≤ ρ) →
      (∀ j ∈ s, j ≠ 0 → ‖Y 0 j - Y 1 j‖ ≤ ρ) → ‖R 0 - R 1‖ ≤ ρ →
      let F := countWeight U W Φ c
      ‖bandZ S F ((1-c)*θ) (X 0) - bandZ S F ((1-c)*θ) (X 1)‖ ≤
        ‖bandZ S W θ (X 0) - bandZ S W θ (X 1)‖ + 3*c*(B*(C*((2*B)*ℓ)) + ρ) := by
  obtain ⟨C,hC,h⟩ := band_path_rec hk hs hn hone
  refine ⟨C,hC,?_⟩
  intro S U M δ i W θ c J ℓ B ρ s X p n a hS hw hreg hθ hθ' hJ hc L Φ V Y R
    hz hf hd hℓ hv hB hV hY hρ dv dy dr
  have z : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have hR (t) (ht : t ∈ I) : ‖R t‖ ≤ B := by
    have hx := (hf t ht).1
    have hr : 0 < ‖X t‖ := hx.1.2.1
    unfold R
    rw [band_radial_projection hS hx.1.1 hr]
    refine (tube_proj_le (norm_gapBaseNormal hS hx.1.1) _).trans ?_
    rwa [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne']
  have hb := zero_lt_one.trans_le hB
  obtain ⟨hm,ha⟩ := band_lift_speeds hS hw hreg hf hd hℓ hv hθ hθ' hV hY hR
  exact h (s := s) (M := M) (δ := δ) (i := i) (X := X) (p := p) (n := fun _ => n) (a := fun _ => a) hS hw hreg hθ hθ' hJ hc
    hz hf (show 0 ≤ 2 * B * ℓ by positivity) hm ha hb (hV 0 z) (hY 0 z) (hR 0 z) hρ dv dy dr

end RemovableSingularityLean.Weights
