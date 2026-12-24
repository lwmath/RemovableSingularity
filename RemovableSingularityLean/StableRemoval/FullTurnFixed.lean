/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Decay on every sufficiently small fixed relative sublevel

§7. Set ε = θ in the quadratic polar bound. This
gives O(θ) directly using the inverse square moment. No choice
of radius depends on θ.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "ν" => radialMeasure

private theorem full_turn_mass_arithmetic {θ E₀ M A C : ℝ}
    (ht : 0 < θ) (ht' : θ ≤ 1) (he : E₀ ≤ A * θ^2) (hm : M ≤ C) :
    (1+θ⁻¹)*E₀ + θ*M ≤ (2*|A|+C)*θ := by
  calc
    _ ≤ (1+θ⁻¹)*(|A| * θ^2) + θ*C :=
      add_le_add (mul_le_mul_of_nonneg_left (he.trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))) (by positivity))
        (mul_le_mul_of_nonneg_left hm ht.le)
    _ = ((θ+1)*|A|+C)*θ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (by linarith only [ht']) (abs_nonneg _)) le_rfl) ht.le

/-- Uniform linear bound on the mass of each fixed sublevel. -/
theorem full_turn_fixed_bound {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ B τ : ℝ, 0 < B ∧ τ ∈ Ioc (0:ℝ) 1 ∧ ∀ {S : Set E3} {a θ η A C : ℝ} {w : E3 → ℝ},
      embedded_surface S → proper_in S P₀ → stationary F S P₀ →
      a ∈ Ioc (0:ℝ) τ → θ ∈ Ioc (0:ℝ) 1 → 0 ≤ η →
      (∃ J, LipschitzOnWith J w S) → HasCompactSupport (S.domRestrict w) →
      (∀ y ∈ S, w y ≠ 0 → ‖y‖ < 1/8) →
      (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S w x‖^2 +
        w x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂ν) ≤ A * θ^2 →
      (∫ x in S, w x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂ν) ≤ C →
      (∫ x in {x ∈ S | relativeCurvatureRadius S x < a}, w x ^ 2 ∂ν) ≤
        B*a^2*(2*|A|+C)*θ := by
  obtain ⟨B,τ,hB,hτ,hτ',hest⟩ := full_turn_mass hl hb hh hf hell
  refine ⟨4*B,τ/2,by positivity,⟨half_pos hτ,by linarith only [hτ']⟩,?_⟩
  intro S a θ η A C w hs hp hstat ha ht hη hw hk hsmall hE hM
  have ha' : 2*a ∈ Ioc (0:ℝ) τ := ⟨mul_pos zero_lt_two ha.1,by linarith only [ha.2]⟩
  have hu := hest hs hp hstat ha' ht.1 hη hw hk hsmall
  rw [show 2*a/2 = a by ring] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (full_turn_mass_arithmetic ht.1 ht.2 hE hM)
    (by positivity)).trans_eq ?_)
  ring

/-- The fixed-radius mass limit in the full turn lemma. -/
theorem full_turn_fixed {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ {ι : Type*} {p : Filter ι} {θ : ι → ℝ} {f : ι → E3 → ℝ}
      {S : Set E3} {η A C : ℝ},
      embedded_surface S → proper_in S P₀ → stationary F S P₀ → 0 ≤ η →
      Tendsto θ p (𝓝 0) →
      (∀ᶠ i in p, 0 < θ i ∧ (∃ J, LipschitzOnWith J (f i) S) ∧
        HasCompactSupport (S.domRestrict (f i)) ∧ (∀ y ∈ S, f i y ≠ 0 → ‖y‖ < 1/8) ∧
        (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S (f i) x‖^2 +
          f i x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂ν) ≤ A * (θ i)^2 ∧
        (∫ x in S, f i x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂ν) ≤ C) →
      ∀ a ∈ Ioc (0:ℝ) τ, Tendsto (fun i =>
        ∫ x in {x ∈ S | relativeCurvatureRadius S x < a}, f i x ^ 2 ∂ν) p (𝓝 0) := by
  obtain ⟨B,τ,_,hτ,hest⟩ := full_turn_fixed_bound hl hb hh hf hell
  refine ⟨τ,hτ,?_⟩
  intro ι p θ f S η A C hs hp hstat hη hθ hfam a ha
  have ht := hθ.const_mul (B*a^2*(2*|A|+C))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [hfam,hθ.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  obtain ⟨hpos,hw,hk,hsmall,hE,hM⟩ := hi
  exact hest hs hp hstat ha ⟨hpos,hi'.le⟩ hη hw hk hsmall hE hM

end RemovableSingularityLean.StableRemoval
