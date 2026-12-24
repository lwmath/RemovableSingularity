/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeRetain
public import RemovableSingularityLean.Weights.BandCubeOmitted
public import RemovableSingularityLean.Weights.BandCubeSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing the finite grid for the actual weighted measure

§6. On every retained cube the cutoff is one and
the entire surface lies in the interior. Only the centers outside
the boundary strips need a segment of twice the counting length.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory Metric LocalGeometry OneSidedCurvature
open scoped ENNReal ContDiff
local notation "E" => ENNReal.ofReal
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_cube_selection {S : Set E3} {δ : ℕ → ℝ} {i j : ℕ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (h : bandNeighbors S)
    (hd : ∀ l, 0 < δ l) (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ 1/4) (hij : i ≤ j) :
    ∀ᶠ M : ℝ in atTop, ∀ {α ε J c η C H τ : ℝ} {k φ : ℝ → ℝ} {χ : E3 → ℝ},
    0 < initialMass S α ε M → 1 ≤ C → 8 ≤ H → η ∈ Ioc (0:ℝ) 1 →
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) → (∀ x, 0 ≤ x → φ x = 1) →
    let A := countCore S M δ (j+1)
    let W := bandIterate S α ε M δ k J c
    let ψ := bandPsi φ η (bandCutoff (δ (j+1+1)*M)/1000)
    let p := bandIntermediate (δ (i+1)*M)
    let T := bandLength (δ (i+1)*M)
    (∀ x ∈ A, |χ x| ≤ 1) → (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    bandStepCosts S M δ j (initialWeight S α ε M) (W j) k α J c φ η C H τ →
    ∀ P : E3 → ℝ, (P = fun x => χ x^2) ∨ (P = fun x => χ x^2 * ψ (relativeCurvatureRadius S x)) →
    let ν := bandCubeMass S A (W (j+1)) P
    IsFiniteMeasure ν ∧
    ∃ (t : ℝ) (u : Fin 3 → ℝ) (s : Finset (ℤ × (Fin 3 → ℤ))) (B : Set E3),
      let Q := bandCube p t u
      let V := {x | Q x ∈ s}
      MeasurableSet B ∧ MeasurableSet V ∧
      ν Vᶜ ≤ E τ + E τ ∧ ν.real B ≤ 24*(2*T/p)*ν.real univ ∧
      (∀ l ∈ s, ∃ x ∈ S, Q x = l) ∧
      (∀ x ∈ S ∩ V, x ∈ countInterior S M δ (j+1) ∧ χ x = 1) ∧
      ∀ x ∈ S ∩ V, x ∉ B → ∀ y, ‖x-y‖ ≤ 2*T*‖x‖ → Q y = Q x := by
  filter_upwards [band_cube_retain h hd hstep (Nat.lt_succ_of_le hij),
    band_cube_small (C := 0) (K := 1) (hd (i+1)) (le_refl 1),
    band_length_small (hd (i+1)),eventually_ge_atTop (0:ℝ)] with M hR hsmall hT hM
  intro α ε J c η C H τ k φ χ h₀ hC hH hη hc hm hl hr A W ψ p T hχ hone hcost P hP ν
  have ha : A ⊆ S ∩ countBand M (j+1) := fun _ hx => hx.1
  have hA := count_core_measurable hs hp M δ (j+1)
  have hcut (x) (hx : x ∈ A) : bandCutoff (δ (j+1)*M) ≤ relativeCurvatureRadius S x :=
    (hx.2.resolve_left (by omega)).le
  have hL := mul_nonneg (hd (j+1+1)).le hM
  have hP' (x) (hx : x ∈ A) : P x ≤ relativeCurvatureRadius S x ^ (-η) := by
    have H₀ := hx.1.2.1
    have hu : relativeCurvatureRadius S x ≤ 1 := (div_le_one H₀).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans (by linarith only [H₀]))
    have hh := band_rare_both hc hm hl hr (hcut x hx) hu hL hη (hχ x hx)
    rcases hP with hP|hP
    · rw [hP]
      exact hh.1
    rw [hP]
    exact hh.2
  have hν : IsFiniteMeasure ν := band_cube_finite h₀ hC hη.2 hA ha hcut hP' hcost
  have hp₀ : 0 < p := by unfold p;rw [band_intermediate];exact exp_pos _
  have hp₁ : p ≤ 1/2 := (le_mul_of_one_le_left hp₀.le
    (by linarith only [one_le_exp (by norm_num : (0:ℝ) ≤ 1)] : 1 ≤ 2*exp 1)).trans hsmall.2.1
  obtain ⟨t,u,B,hB,hb,hb'⟩ := band_cube_boundary hν hp₀ hp₁
    (mul_pos zero_lt_two (show 0 < T from exp_pos _)) (by linarith only [hT.1])
  obtain ⟨s,hc',hv,hm'⟩ := hR t u
  let V := {x | bandCube p t u x ∈ s}
  have hV : MeasurableSet V := (band_cube_measurable p t u) s.measurableSet
  have hi (x) (hx : x ∈ S ∩ V) := hv x hx.1 hx.2
  refine ⟨hν,t,u,s,B,hB,hV,?_,hb,?_,fun x hx => ⟨hi x hx,hone x (hi x hx)⟩,
    fun x hx hn => hb' x hn (hi x hx).1.2.1⟩
  · have hh := band_cube_omitted hcost hc hm hl hr hη hH hL hA ha hcut hχ hV
      (fun x hx => hm' x ⟨ha hx,hcut x hx⟩) P hP
    unfold ν
    change bandCubeMass S A (bandIterate S α ε M δ k J c (j+1)) P Vᶜ ≤ _
    rw [bandIterate]
    exact hh
  intro l hl'
  obtain ⟨x,hx,hx'⟩ := hc' l hl'
  exact ⟨x,hx.1.1.1,hx'⟩

end RemovableSingularityLean.Weights
