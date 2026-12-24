/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBEnergyJacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import RemovableSingularityLean.LocalGeometry.GBEnergyLocalize
import RemovableSingularityLean.LocalGeometry.GBEnergyAlgebra
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interior integral estimate for a first-order planar system

§2. Applied to the gradient minus an affine field, this
allows an arbitrary affine approximation, without presupposing that
the matrix of its slopes is symmetric.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Interior bound from the size, curl and elliptic contraction of a
field. The coefficients can vary arbitrarily between the stated bounds. -/
theorem graphbound_field_energy {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : Plane) (s : ℝ), 0 < s →
    ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (G : Fin 2 → Plane → ℝ),
      (∀ y ∈ ball x (2*s), ∀ j, ContDiffAt ℝ 1 (G j) y) →
      (∀ y ∈ ball x (2*s), ∀ j, |G j y| ≤ K*s) →
      (∀ y ∈ ball x (2*s), ∀ i j, |A y i j| ≤ K) →
      (∀ y ∈ ball x (2*s), ∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A y i j * w i * w j) →
      (∀ y ∈ ball x (2*s), |∑ i, ∑ j, A y i j * fderiv ℝ (G j) y (e i)| ≤ K) →
      (∀ y ∈ ball x (2*s), |fderiv ℝ (G 0) y (e 1) - fderiv ℝ (G 1) y (e 0)| ≤ K) →
      ∀ i j, (∫ y in ball x s, |fderiv ℝ (G j) y (e i)|) ≤ M*s^2 := by
  obtain ⟨B,hB,h⟩ := graphbound_localize hK
  let C := (B + K * B + K) ^ 2 / ν / ν
  refine ⟨4 * Real.pi * C, by unfold C; positivity, ?_⟩
  intro x s hs A G hG hsize ha hell htr hsk i j
  obtain ⟨F, hc, hsup, he, ht, hk⟩ := h x s hs A G hG hsize ha htr hsk
  let H := fun y i j => fderiv ℝ (F j) y (e i)
  let J := fun y => H y 0 0 * H y 1 1 - H y 1 0 * H y 0 1
  let D := ball x (2*s)
  have hc' (i j) : Continuous (fun y => H y i j) :=
    ((hc j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' (j) : HasCompactSupport (F j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((hsup j).trans ball_subset_closedBall)
  have hh (i j) : HasCompactSupport (fun y => H y i j) := (hs' j).fderiv_apply ℝ _
  have hi : IntegrableOn J D := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_ |>.integrableOn
    · exact ((hc' _ _).mul (hc' _ _)).sub ((hc' _ _).mul (hc' _ _))
    · exact (hh 0 0).mul_right.sub (hh 1 0).mul_right
  have hj : (∫ y in D, J y) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_jacobian_zero (hc 0) (hc 1) (hs' 0) (hs' 1) (e 0) (e 1)
    · intro y hy
      have hz := fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport (F 0) from fun h => hy (hsup 0 h))
      simp [J, H, hz]
  have hi' : IntegrableOn (fun y => |H y i j|) D :=
    ((hc' i j).integrable_of_hasCompactSupport (hh i j)).abs.integrableOn
  have harea : volume.real D = (2*s) ^ 2 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*s),
      ENNReal.toReal_ofReal Real.pi_pos.le]
  calc
    _ = ∫ y in ball x s, |H y i j| := by
      exact setIntegral_congr_fun measurableSet_ball fun y hy => by simp only [H, he y hy j]
    _ ≤ ∫ y in D, |H y i j| := setIntegral_mono_set hi' (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ (ball_subset_ball (by linarith : s ≤ 2*s)))
    _ = ∫ y in D, |H y i j| + J y := by rw [integral_add hi' hi, hj, add_zero]
    _ ≤ ∫ _ in D, C :=
      setIntegral_mono_on (hi'.add hi)
        (integrableOn_const measure_ball_ne_top) measurableSet_ball
        fun y hy => graphbound_entry_det hν hK hB (F := H y) (ha _ hy) (hell _ hy)
          (ht _ hy) (hk _ hy) i j
    _ = _ := by rw [setIntegral_const, smul_eq_mul, harea]; ring

end RemovableSingularityLean.LocalGeometry
