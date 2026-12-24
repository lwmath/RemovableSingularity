/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Compactly supported tests and multiplication by coefficients

§2. The test in the weak derivative identity is multiplied by
a coefficient which is only C¹ on the graph disk. Its zero extension
is handled using the support of the test.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Metric MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {p : ℝ≥0∞} {r : ℝ}

omit [NormedSpace ℝ V] in
theorem jo_disk_memLp {F : Plane → V} (h : ContinuousOn F (K r)) (q : ℝ≥0∞) :
    MemLp F q (μ r) := by
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨c, hc⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn h
  refine MemLp.of_bound ((h.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) c ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using
    hc x (ball_subset_closedBall hx)

theorem jo_disk_integrable {F : Plane → V} {h : Plane → ℝ}
    (hp : 1 ≤ p) (hF : MemLp F p (μ r)) (hh : ContinuousOn h (K r)) :
    IntegrableOn (fun x => h x • F x) (B r) := by
  have : IsFiniteMeasure (μ r) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact MemLp.integrable hp ((jo_disk_memLp hh ∞).smul hF)

/-- Classical first derivatives of a C¹ field are its weak derivatives
against any compactly supported C¹ test in the disk. -/
theorem jo_disk_ibp {F : Plane → V} {φ : Plane → ℝ}
    (hc : ∀ x ∈ B r, ContDiffAt ℝ 1 F x) (v : Plane)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ B r) :
    (∫ x in B r, φ x • D F x v) = -(∫ x in B r, D φ x v • F x) := by
  have hF : ContinuousOn F (tsupport φ) :=
    fun x hx => (hc x (ht hx)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun x => D F x v) (tsupport φ) := by
    intro x hx
    have h := (hc x (ht hx)).fderiv_right (m := 0) (by decide)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hdφ : Continuous (fun x => D φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint {g : Plane → V} (hg : ContinuousOn g (tsupport φ))
      (hz : ∀ x ∉ tsupport φ, g x = 0) : Integrable g :=
    (hg.integrableOn_compact hs).integrable_of_forall_notMem_eq_zero hz
  have he (x) (hx : x ∉ tsupport φ) : φ x • D F x v = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have he' (x) (hx : x ∉ tsupport φ) : D φ x v • F x = 0 := by
    simp [fderiv_of_notMem_tsupport ℝ hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => he x (mt (@ht x) hx)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => he' x (mt (@ht x) hx))]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (hint (hdφ.continuousOn.smul hF) he') (hint (hφ.continuous.continuousOn.smul hd) he)
    (hint (hφ.continuous.continuousOn.smul hF) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
    (fun x _ => hφ.differentiable one_ne_zero x)
    (fun x hx => (hc x (ht hx)).differentiableAt one_ne_zero)

/-- The product is a valid test even if the second factor has no
regularity outside the disk. -/
theorem jo_test_product {φ b : Plane → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ B r)
    (hb : ∀ x ∈ B r, ContDiffAt ℝ 1 b x) :
    ContDiff ℝ 1 (φ * b) ∧ HasCompactSupport (φ * b) ∧ tsupport (φ * b) ⊆ B r := by
  have hsub : tsupport (φ * b) ⊆ tsupport φ := tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hs.mul_right, hsub.trans ht⟩
  by_cases hx : x ∈ tsupport φ
  · exact hφ.contDiffAt.mul (hb x (ht hx))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport φ) |>.eventually_mem hx]
      with y hy using image_eq_zero_of_notMem_tsupport (mt (@hsub y) hy)

end RemovableSingularityLean.LocalGeometry
