/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The two entries after weak differentiation

§4. Symmetry and vanishing trace pass to the weak
derivative. Take one set of full measure for both partials.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric MeasureTheory Set LocalGeometry
open scoped ENNReal ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (Ω t)

variable {r : ℝ} {q : ℝ≥0∞}

private theorem higher_weak_eq (hp : 1 ≤ q) (v : Plane) {u g a b : Plane → ℝ}
    (hu : MemLp a q (μ r) ∧ ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω r → (∫ x in Ω r, a x * φ x) = -(∫ x in Ω r, u x * D φ x v))
    (hg : MemLp b q (μ r) ∧ ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω r → (∫ x in Ω r, b x * φ x) = -(∫ x in Ω r, g x * D φ x v))
    (c : ℝ) (he : ∀ x ∈ Ω r, u x = c * g x) :
    ∀ᵐ x ∂(μ r), a x = c * b x := by
  have : IsFiniteMeasure (μ r) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : IntegrableOn (fun x => a x - c * b x) (Ω r) :=
    (hu.1.sub (hg.1.const_mul c)).integrable hp
  rw [ae_restrict_iff' measurableSet_ball]
  refine (isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hi.locallyIntegrableOn ?_).mono fun _ hx hx' => sub_eq_zero.mp (hx hx')
  intro φ hφ hs ht
  have hz (x) (hx : x ∉ Ω r) : φ x • (a x - c * b x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp only [smul_eq_mul, mul_sub, mul_left_comm (φ _) c]
  have ia : IntegrableOn (fun x => φ x * a x) (Ω r) :=
    jo_disk_integrable hp hu.1 hφ.continuous.continuousOn
  have ib : IntegrableOn (fun x => φ x * b x) (Ω r) :=
    jo_disk_integrable hp hg.1 hφ.continuous.continuousOn
  rw [integral_sub ia (ib.const_mul c), integral_const_mul,
    sub_eq_zero]
  simp_rw [mul_comm (φ _)]
  rw [hu.2 φ (hφ.of_le (by simp)) hs ht, hg.2 φ (hφ.of_le (by simp)) hs ht, mul_neg,
    ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [he x hx,mul_assoc]

theorem higher_weak_entries (hp : 1 ≤ q) {T : Plane → Mat} {dT : Plane → Fin 2 → Mat}
    (ht : ∀ x ∈ Ω r, T x = !![T x 0 0, T x 0 1; T x 0 1, -T x 0 0])
    (hw : ∀ k i j, MemLp (fun x => dT x k i j) q (μ r) ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω r →
        (∫ x in Ω r, dT x k i j * φ x) = -(∫ x in Ω r, T x i j * D φ x (e k))) :
    ∀ᵐ x ∂(μ r), ∀ k, dT x k =
      !![dT x k 0 0, dT x k 0 1; dT x k 0 1, -dT x k 0 0] := by
  refine ae_all_iff.mpr fun k => ?_
  have h₁ := higher_weak_eq hp (e k) (hw k 1 0) (hw k 0 1) 1 fun x hx => by
    rw [one_mul]
    exact congrArg (fun M : Mat => M 1 0) (ht x hx)
  have h₂ := higher_weak_eq hp (e k) (hw k 1 1) (hw k 0 0) (-1) fun x hx => by
    rw [neg_one_mul]
    exact congrArg (fun M : Mat => M 1 1) (ht x hx)
  filter_upwards [h₁,h₂] with x hx hy
  rw [one_mul] at hx
  rw [neg_one_mul] at hy
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hx | exact hy

end RemovableSingularityLean.OneSidedCurvature
