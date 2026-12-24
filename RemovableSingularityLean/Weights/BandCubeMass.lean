/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareTransfer
public import RemovableSingularityLean.Weights.BandCubeInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted boundary loss before the current moment estimate

§6. Use the previous step cost for finiteness
only. The boundary estimate keeps the entire current moment on the right.
The multiplier P includes the squared cutoff and, when needed, the profile.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal

@[expose] noncomputable def bandCubeMass (S A : Set E3) (W P : E3 → ℝ) : Measure E3 :=
  (radialMeasure.restrict A).withDensity
    (fun x => E (W x * relativeCurvatureRadius S x ^ (-2 : ℝ) * P x))

variable {S A : Set E3} {α ε M J c η C H τ : ℝ} {P : E3 → ℝ}
  {δ : ℕ → ℝ} {j : ℕ}

theorem band_cube_finite {k φ : ℝ → ℝ}
    (h₀ : 0 < initialMass S α ε M) (hC : 1 ≤ C) (hη : η ≤ 1)
    (hA : MeasurableSet A) (ha : A ⊆ S ∩ countBand M (j+1))
    (hcut : ∀ x ∈ A, bandCutoff (δ (j+1)*M) ≤ relativeCurvatureRadius S x)
    (hP : ∀ x ∈ A, P x ≤ relativeCurvatureRadius S x ^ (-η))
    (hcost : bandStepCosts S M δ j (initialWeight S α ε M)
      (bandIterate S α ε M δ k J c j) k α J c φ η C H τ) :
    IsFiniteMeasure (bandCubeMass S A (bandIterate S α ε M δ k J c (j+1)) P) := by
  let W := initialWeight S α ε M
  let V := bandIterate S α ε M δ k J c (j+1)
  let L := δ (j+1)*M
  let D := (2*C^c)^(j+1) * exp (c * (∑ l ∈ Finset.range (j+1), δ (l+1)) * M)
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 ≤ D := by unfold D;positivity
  have hi : IntegrableOn (initialKernel α ε M) (S ∩ initialBand M 0) (surfaceMeasure E3) := by
    by_contra h
    exact h₀.ne' (integral_undef h)
  have hsub : A ⊆ S ∩ initialBand M 0 :=
    fun x hx => ⟨(ha hx).1,count_band_subset M (j+1) (ha hx).2⟩
  have hw := (initial_measure (S := S) hA (fun x hx => (hsub hx).2.1) (hi.mono_set hsub)).1
  have hp (x) (hx : x ∈ A) : 0 ≤ W x :=
    (band_initial_pos h₀ δ x ⟨⟨(ha hx).1,by simpa [countBand] using (hsub hx).2⟩,
      Or.inl rfl⟩).le
  have hmass : (∫⁻ x in A ∩ univ, E (W x) ∂radialMeasure) ≤
      E (∫ x in A, W x ∂radialMeasure) := by
    rw [inter_univ,ofReal_integral_eq_lintegral_ofReal hw
      ((ae_restrict_mem hA).mono hp)]
  have he := band_rare_transfer (S := S) (V := V) (P := P) (c := 0)
    (L := L) hA hη hd hmass
  rw [inter_univ] at he
  constructor
  rw [bandCubeMass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine lt_of_le_of_lt (he ?_) ENNReal.ofReal_lt_top
  intro x hx d
  have hr := (ha hx).2.1
  have hd' : d ≤ 1 := (div_le_one hr).mpr
    ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans (by linarith only [hr]))
  have hL : 0 < bandCutoff L := exp_pos _
  have hx' : x ∈ countDomain S M δ (j+1) :=
    ⟨ha hx,Or.inr (by change bandCutoff L/10 < _;linarith only [hL,hcut x hx])⟩
  obtain ⟨hv,hv'⟩ := hcost.2.2.2.2.1 x hx'
  refine ⟨hcut x hx,hd',hp x hx,hv,?_,hP x hx⟩
  rw [mul_zero,zero_mul,exp_zero,mul_one]
  exact hv'

theorem band_cube_boundary {W : E3 → ℝ} {p ℓ : ℝ}
    (hν : IsFiniteMeasure (bandCubeMass S A W P))
    (hp : 0 < p) (hp' : p ≤ 1/2) (hℓ : 0 < ℓ) (hu : ℓ ≤ 1/2) :
    let ν := bandCubeMass S A W P
    ∃ (t : ℝ) (u : Fin 3 → ℝ) (B : Set E3), MeasurableSet B ∧
      ν.real B ≤ 24*(ℓ/p)*ν.real univ ∧
      ∀ x ∉ B, 0 < ‖x‖ → ∀ y, ‖x-y‖ ≤ ℓ * ‖x‖ → bandCube p t u y = bandCube p t u x := by
  intro ν
  obtain ⟨t,_,u,_,hm,hh⟩ := band_cube_grid ν p (div_pos hℓ hp)
  have h : 2*ℓ ≤ ℓ/p := (le_div_iff₀ hp).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hp' hℓ.le])
  exact ⟨t,u,_,hm,hh,fun _ hx hr _ hd =>
    band_cube_interior hr hp hℓ.le hu h (div_mul_cancel₀ _ hp.ne').ge hx hd⟩

end RemovableSingularityLean.Weights
