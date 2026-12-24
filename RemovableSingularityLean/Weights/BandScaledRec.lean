/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLiftRec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The gradient increment in units of the initial curvature radius

§6. The path length carries one factor of the initial
relative radius. This cancels the scale of the two logarithmic speeds.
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

theorem band_scaled_rec (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S U : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {W : E3 → ℝ}
      {θ c J ℓ B ρ : ℝ} {s : Finset ℝ} {X : ℝ → E3} {p : ℝ → E3 → E3}
      {n : E3 → E3} {a : ℝ → E3 → ℝ}, embedded_surface S →
      (∀ y ∈ countDomain S M δ i, 0 < W y) → bandRegular E3 S (countDomain S M δ i) W →
      0 < θ → θ ≤ 1 → 1 ≤ J → 0 ≤ c →
      let L := δ (i+1)*M
      let Φ := countPhi S W k θ L J
      let d := relativeCurvatureRadius S (X 0)
      let V := fun t => bandPatchV S W θ (p t) n a (X t)
      let Y := fun t => bandPatchY (p t) a (X t)
      let R := fun t => bandR S (X t)
      0 < countNormalizer U W Φ c →
      (∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a) →
      DifferentiableOn ℝ X I → 0 ≤ ℓ → (∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * d * ‖X t‖) →
      1 ≤ B → (∀ t ∈ I, ∀ j ∈ s, d * ‖V t j‖ ≤ B) →
      (∀ t ∈ I, ∀ j ∈ s, j ≠ 0 → d * ‖Y t j‖ ≤ B) → 0 ≤ ρ → (∀ j ∈ s, d * ‖V 0 j - V 1 j‖ ≤ ρ) →
      (∀ j ∈ s, j ≠ 0 → d * ‖Y 0 j - Y 1 j‖ ≤ ρ) → d * ‖R 0 - R 1‖ ≤ ρ →
      let F := countWeight U W Φ c
      d * ‖bandZ S F ((1-c)*θ) (X 0) - bandZ S F ((1-c)*θ) (X 1)‖ ≤
        d * ‖bandZ S W θ (X 0) - bandZ S W θ (X 1)‖ + 3*c*(2*C*B^2*ℓ + ρ) := by
  obtain ⟨C,hC,h⟩ := band_lift_rec hk hs hn hone
  refine ⟨C,hC,?_⟩
  intro S U M δ i W θ c J ℓ B ρ s X p n a hS hw hreg hθ hθ' hJ hc L Φ d V Y R
    hz hf hd hℓ hv hB hV hY hρ dv dy dr F
  have hx := (hf 0 (left_mem_Icc.mpr zero_le_one)).1
  have hr : 0 < ‖X 0‖ := hx.1.2.1
  have hd₀ : 0 < d := div_pos (cappedRadius_pos hS (by positivity) hx.1.1) hr
  have hd₁ : d ≤ 1 := (div_le_iff₀ hr).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖X 0‖ / 100) S (X 0)).trans (by linarith only [hr]))
  have hB' : 1 ≤ B / d := (le_div_iff₀' hd₀).mpr (by rw [mul_one]; exact hd₁.trans hB)
  have he := h (X := X) (p := p) (n := n) (a := a) hS hw hreg hθ hθ' hJ hc hz hf hd
    (mul_nonneg hℓ hd₀.le) hv hB'
    (fun t ht j hj => (le_div_iff₀' hd₀).mpr (hV t ht j hj))
    (fun t ht j hj hj' => (le_div_iff₀' hd₀).mpr (hY t ht j hj hj'))
    (div_nonneg hρ hd₀.le)
    (fun j hj => (le_div_iff₀' hd₀).mpr (dv j hj))
    (fun j hj hj' => (le_div_iff₀' hd₀).mpr (dy j hj hj'))
    ((le_div_iff₀' hd₀).mpr dr)
  refine (mul_le_mul_of_nonneg_left he hd₀.le).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

end RemovableSingularityLean.Weights
