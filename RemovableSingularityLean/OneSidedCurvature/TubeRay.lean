/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRaySlope
public import RemovableSingularityLean.OneSidedCurvature.MassTest
import RemovableSingularityLean.OneSidedCurvature.MassJacobi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi density on the low portion of a surface ray

§4. Evaluate the height derivative along a unit-speed
ray on the surface. The bound at each low endpoint uses only the
energy at heights below 4t on the same radial section.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff
local notation "E" => ENNReal.ofReal

/-- The density of the low-height energy on the outer window. -/
@[expose] noncomputable def tubeRayEnergy (H f D : E3 → ℝ) (t η : ℝ) (y : E3) : ℝ≥0∞ :=
  if H y < 4 * t then E (D y ^ 2 + f y ^ (2 + η) / t ^ 2) else 0

theorem tube_ray {S : Set E3} {γ : ℝ → E3} {H f D : E3 → ℝ} {j d K : ℝ → ℝ}
    {s t R η C : ℝ} {I : Set ℝ}
    (ht : 0 < t) (hR : 2 ≤ R) (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1)
    (hs : 0 < s) (hsR : s ≤ R * t) (hi : Ioc 0 s ⊆ I) (hH : H (γ s) < 2 * t)
    (hC : 0 ≤ C) (hshort : C * (R * t) ^ 2 ≤ 1 / 8)
    (hS : embedded_surface S) (hf : ContinuousOn f S)
    (hreg : ∀ y ∈ S, ContDiffAt ℝ 1 H y)
    (hb : ∀ y ∈ S, f y ∈ Icc (0 : ℝ) 1 ∧ ‖gapBaseGradient S H y‖ ≤ 2 * f y)
    (hj : j 0 = 0) (hd : d 0 = 1) (hk : ContinuousOn K (Icc 0 s))
    (h : ∀ u ∈ Icc 0 s, HasDerivAt j (d u) u ∧ HasDerivAt d (-K u * j u) u ∧
      K u ≤ C ∧ -K u ≤ 2 * D (γ u) ^ 2 + C ∧ ContDiffAt ℝ 1 γ u ∧
      (∀ᶠ v in 𝓝 u, γ v ∈ S) ∧ ‖deriv γ u‖ = 1) :
    E (j s) ≤ E (R * t) * (E 4 + E ((4 + 1024 * Real.exp 1) * (1 + Real.log R)) *
      ∫⁻ u in I, tubeRayEnergy H f D t η (γ u) * E (j u)) := by
  let W := fun u => tubeRayEnergy H f D t η (γ u) * E (j u)
  have hr := hs.trans_le hsR
  by_cases hbig : j s ≤ 4 * s
  · have hb' : j s ≤ R * t * 4 := by linarith only [hbig,hsR]
    refine (ENNReal.ofReal_le_ofReal hb').trans ?_
    rw [ENNReal.ofReal_mul hr.le]
    exact mul_le_mul_right le_self_add _
  have hx (u) (hu : u ∈ Icc 0 s) : γ u ∈ S := (h u hu).2.2.2.2.2.1.self_of_nhds
  have hcγ : ContinuousOn γ (Icc 0 s) :=
    fun u hu => (h u hu).2.2.2.2.1.continuousAt.continuousWithinAt
  have htst (u) (hu : u ∈ Icc 0 s) := mass_test_deriv hS
    (h u hu).2.2.2.2.1 (h u hu).2.2.2.2.2.1 (h u hu).2.2.2.2.2.2
    (hreg _ (hx u hu)).contDiffWithinAt
  have hshort' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsR 2) hC).trans hshort
  have hj' := fun u hu => (h u hu).1
  have hd' := fun u hu => (h u hu).2.1
  have hk' := fun u hu => (h u hu).2.2.1
  have hlow := mass_jacobi_lower hj hd hj' hd' hC hk' hshort'
  have hw (u) (hu : u ∈ Ioc 0 s) (h₀ : H (γ u) < 4 * t) :
      E ((-K u - C) * j u) ≤ E 2 * W u ∧
      E (f (γ u) ^ (2 + η) / t ^ 2 * j u) ≤ E 2 * W u := by
    have hu' := Ioc_subset_Icc_self hu
    have hj₀ := (div_nonneg hu.1.le zero_le_two).trans (hlow u hu')
    have hf₀ := (hb _ (hx u hu')).1.1
    have hpos : 0 ≤ f (γ u) ^ (2 + η) / t ^ 2 := by positivity
    unfold W tubeRayEnergy
    rw [ite_eq_left h₀,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul zero_le_two,
      ← mul_assoc]
    constructor <;> apply ENNReal.ofReal_le_ofReal <;>
      apply mul_le_mul_of_nonneg_right _ hj₀
    · linarith only [(h u hu').2.2.2.1,hpos]
    · linarith only [sq_nonneg (D (γ u)),hpos]
  obtain ⟨L,hL,hjL,hcost⟩ := tube_ray_slope ht hR hη hsmall hs hsR hi hH hC hshort'
    hj hd hj' hd' hk hk' (fun u hu => (htst u hu).1.continuousWithinAt)
    (hf.comp hcγ hx) (fun u hu => (htst u hu).2.1)
    (fun u hu => ⟨(hb _ (hx u hu)).1,(neg_le_abs _).trans
      ((htst u hu).2.2.trans (hb _ (hx u hu)).2)⟩) (w := fun u => E 2 * W u)
    hw (lt_of_not_ge hbig)
  have hlog := Real.log_nonneg (by linarith : 1 ≤ R)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)] at hcost
  have hb' : j s ≤ R * t * L := hjL.trans
    ((mul_le_mul_of_nonneg_left hsR hL.le).trans_eq (mul_comm _ _))
  refine (ENNReal.ofReal_le_ofReal hb').trans ?_
  rw [ENNReal.ofReal_mul hr.le]
  refine mul_le_mul_right (hcost.trans ((mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _).trans
    (le_add_of_nonneg_left (by positivity)))) _
  linarith only [hlog]


end RemovableSingularityLean.OneSidedCurvature
