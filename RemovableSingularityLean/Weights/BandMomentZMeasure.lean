/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentMixedMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changing measure in the operator estimate

§7. The output and the input in the cube estimate use
the same physical profile. The tolerance for the two small errors
can depend on the bound for N c. No bound on the current moment
is used when fixing it.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory OneSidedCurvature LocalGeometry
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_moment_z_measure {S : Set E3} {δ : ℕ → ℝ} {M η ζ e c : ℝ} {j : ℕ}
    {χ W X O : E3 → ℝ} {φ : ℝ → ℝ} :
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let ψ := bandPsi φ η (bandCutoff (δ (j+1)*M)/1000)
    let T := fun x => χ x^2 * bandMomentDensity S W φ η M δ j x
    let a := fun x => χ x^2 * W x * ψ (d x)
    let b := fun x => χ x^2 * ψ (d x)
    let w := U.indicator (fun x => ‖x‖^(-2:ℝ) * b x * W x)
    let r := fun x => 1/(d x)^2
    let V := fun f : E3 → ℝ => fun x => (w x * 1)*f x
    let I := fun f : E3 → ℝ => ∫ x in S, V f x ∂μ
    let J := fun f : E3 → ℝ => ∫ x in U, f x ∂radialMeasure
    MeasurableSet S → MeasurableSet U →
    IntegrableOn (V X) S μ → IntegrableOn (V O) S μ → IntegrableOn (V r) S μ →
    √(I O) ≤ (1+ζ*c)*√(I X) + c*e*(1+√(I r)) →
      IntegrableOn (fun x => a x*X x) U radialMeasure ∧
      IntegrableOn (fun x => a x*O x) U radialMeasure ∧ IntegrableOn T U radialMeasure ∧
      √(J (fun x => a x*O x)) ≤ (1+c*ζ)*√(J (fun x => a x*X x)) + c*e*(1+√(J T)) := by
  intro U d ψ T a b w r V I J hs hu hx ho ht h
  have ha : U ⊆ S := fun _ h' => h'.1.1
  have hv (f : E3 → ℝ) (hi : IntegrableOn (V f) S μ) :
      IntegrableOn (fun x => a x*f x) U radialMeasure ∧ J (fun x => a x*f x) = I f := by
    refine band_moment_measure hs hu ha hi (fun x hx' => by simp [V,w,hx'.2]) ?_
    intro x hx'
    unfold V w b a
    rw [indicator_of_mem hx']
    ring
  obtain ⟨hit,he⟩ := band_moment_measure (f := T) hs hu ha ht
    (fun x hx' => by simp [V,w,hx'.2]) (by
      intro x hx'
      change V r x = ‖x‖^(-2:ℝ) * (χ x^2 * (W x * d x^(-2:ℝ) * ψ (d x)))
      unfold V w r b
      rw [indicator_of_mem hx',rpow_neg (show 0 ≤ d x from div_nonneg ENNReal.toReal_nonneg (norm_nonneg x)),
        rpow_two]
      ring)
  change J T = I r at he
  refine ⟨(hv _ hx).1,(hv _ ho).1,hit,?_⟩
  rw [(hv _ ho).2,(hv _ hx).2,he,mul_comm c ζ]
  exact h

theorem band_moment_z_budget {A η v K c : ℝ} (N : ℕ) (hA : 0 < A)
    (hη : 0 < η) (hv : 0 < v) (hK : 0 ≤ K) :
    ∃ e : ℝ, 0 < e ∧ ∀ {b m : ℝ}, 0 ≤ b → 0 ≤ m → b ≤ A^2*exp (η*A)*m →
      let ρ := e*(1+√b) + √(2*K*(e^2*b + e^2))
      0 ≤ ρ ∧ (N*c*ρ)^2 ≤ v*η^2*m + 1 := by
  let L := A^2*exp (η*A)
  let D := 2*(N*c)^2*(1+√(2*K))^2
  have hL : 0 < L := by unfold L; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  let a := min 1 (v*η^2/L)
  have ha : 0 < a := lt_min one_pos (by positivity)
  let e := √(a/(D+1))
  have he : 0 < e := by unfold e; positivity
  have h₀ : D*e^2 ≤ a := by
    unfold e
    rw [sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right (show D ≤ D+1 from le_add_of_nonneg_right zero_le_one) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have h₁ : D*e^2 ≤ 1 := h₀.trans (min_le_left _ _)
  have h₂ : D*e^2 * L ≤ v*η^2 := (le_div_iff₀ hL).mp (h₀.trans (min_le_right _ _))
  refine ⟨e,he,?_⟩
  intro b m hb hm hcmp ρ
  have hp : 0 ≤ ρ := by unfold ρ; positivity
  have h₃ : √(2*K*(e^2*b + e^2)) ≤ √(2*K)*e*(1+√b) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt (show 0 ≤ 2*K by positivity)]
    have hh := mul_nonneg (show 0 ≤ K*e^2 by positivity) (sqrt_nonneg b)
    rw [add_sq,sq_sqrt hb]
    linarith only [hh]
  have hρ : ρ ≤ e*(1+√(2*K))*(1+√b) := by
    unfold ρ
    linarith only [h₃]
  have h₄ : (1+√b)^2 ≤ 2*(b+1) := by
    have hh := sq_nonneg (√b-1)
    rw [sub_sq,sq_sqrt hb] at hh
    rw [add_sq,sq_sqrt hb]
    linarith only [hh]
  refine ⟨hp,?_⟩
  calc
    _ = (N*c)^2*ρ^2 := mul_pow _ _ _
    _ ≤ (N*c)^2*(e*(1+√(2*K))*(1+√b))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hρ _) (sq_nonneg _)
    _ = D*e^2/2*(1+√b)^2 := by unfold D;ring
    _ ≤ D*e^2/2*(2*(b+1)) := mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ ≤ v*η^2*m + 1 := by
      change b ≤ L*m at hcmp
      linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hm,
        mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤ D*e^2)]

end RemovableSingularityLean.Weights