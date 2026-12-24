/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareDecay
public import RemovableSingularityLean.Weights.BandCore
import RemovableSingularityLean.Weights.BandRareProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional sets in the physical residual estimate

§6 and §7. One threshold works for all the
previous lists, both cutoff profiles and every multiplier with the
specified upper bound. The proof uses the step costs but no moment
bound on the current stage.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})
local notation "E" => ENNReal.ofReal

theorem band_moment_rare_core {S : Set E3} {δ : ℕ → ℝ} {j : ℕ}
    {α c η C τ B R ξ : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) (hd : ∀ l, 0 < δ l)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1) / δ l ≤ 1 / 4)
    (ha : α ∈ Ioc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) (1/6)) (hη : η ∈ Ioc (0:ℝ) 1)
    (hC : 1 ≤ C) (hτ : 3*τ ≤ 1/2) (hB : 0 ≤ B)
    (J : ℝ) (hR : 0 < R) (hξ : 0 < ξ) :
    ∀ᶠ M : ℝ in atTop, ∀ i < j+1, ∀ {ε H : ℝ} {k φ : ℝ → ℝ},
      let θ := bandExponent α c i
      let U := bandIterate S α ε M δ k J c
      let L := δ (i+1)*M
      let A := countCore S M δ (j+1)
      let D := A ∩ bandExceptional S (U i) θ L J
      let d := relativeCurvatureRadius S
      let ψ := bandPsi φ η (bandCutoff (δ (j+1+1)*M)/1000)
      ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) → (∀ x, 0 ≤ x → φ x = 1) →
      (∀ y ∈ countDomain S M δ i, 0 < U i y) →
      bandRegular E3 S (countDomain S M δ i) (U i) →
      (∀ y ∈ countDomain S M δ i, d y * ‖bandZ S (U i) θ y‖ ≤ B) →
      (∀ l < j+1, bandStepCosts S M δ l (initialWeight S α ε M) (U l) k α J c φ η C H τ) →
      ∀ χ : E3 → ℝ, (∀ x ∈ A, |χ x| ≤ 1) → ∀ b : E3 → ℝ,
      (b = fun x => χ x^2) ∨ (b = fun x => χ x^2 * ψ (d x)) →
      let f := fun x => U (j+1) x * d x^(-2:ℝ) * b x
      (∫⁻ x in D, E (f x) ∂radialMeasure) ≤ E ξ ∧
      ∀ q : E3 → ℝ, (∀ x ∈ A, q x ≤ R) →
        (∫⁻ x in D, E (f x * q x) ∂radialMeasure) ≤ E ξ := by
  let ξ₀ := min ξ (ξ/R)
  have hξ₀ : 0 < ξ₀ := lt_min hξ (div_pos hξ hR)
  have hr := (Finset.eventually_all (Finset.range (j+1))).mpr fun i hi =>
    band_rare_decay hs hp h hd hstep (Finset.mem_range.mp hi) ha hc hη.2 hC hτ hB J hξ₀
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with M hrare hM
  intro i hi ε H k φ θ U L A D d ψ hf hm hl hu hpos hreg hZ hcost χ hχ b hb f
  have hA := count_core_measurable hs hp M δ (j+1)
  have hcut (x) (hx : x ∈ A) : bandCutoff (δ (j+1)*M) ≤ d x :=
    (hx.2.resolve_left (Nat.succ_ne_zero _)).le
  have hP (x) (hx : x ∈ A) : 0 ≤ b x ∧ b x ≤ d x^(-η) := by
    have hu' : d x ≤ 1 := (div_le_one hx.1.2.1).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans
        (by linarith only [hx.1.2.1]))
    have h₀ := band_rare_both hf hm hl hu (hcut x hx) hu'
      (mul_nonneg (hd (j+1+1)).le hM) hη (hχ x hx)
    rcases hb with rfl|rfl
    · exact ⟨sq_nonneg _,h₀.1⟩
    exact ⟨mul_nonneg (sq_nonneg _) (exp_pos _).le,h₀.2⟩
  have H₀ := hrare i (Finset.mem_range.mpr hi) hpos hreg hZ hcost A hA
    (fun _ hx => hx.1) hcut
  refine ⟨(H₀ b (fun x hx => (hP x hx).2)).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)),?_⟩
  intro q hq
  let a := fun x => b x * (q x/R)
  have h₁ := H₀ a (fun x hx =>
    (mul_le_of_le_one_right (hP x hx).1 ((div_le_one hR).mpr (hq x hx))).trans (hP x hx).2)
  have he (x) : f x * q x = R * (U (j+1) x * d x^(-2:ℝ) * a x) := by
    unfold f a
    field_simp
  have hsmall : R * ξ₀ ≤ ξ := (le_div_iff₀' hR).mp (min_le_right _ _)
  simp_rw [he,ENNReal.ofReal_mul hR.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h₁ (E R)).trans ?_
  rw [← ENNReal.ofReal_mul hR.le]
  exact ENNReal.ofReal_le_ofReal hsmall

end RemovableSingularityLean.Weights