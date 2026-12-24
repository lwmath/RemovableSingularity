/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOWeakTest
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Product rule for vector-valued weak derivatives on an interior disk

§2. Test the scalar derivative against components of the
C¹ vector coefficient times the original test. Pairing with all
constant vectors gives a Bochner integral identity.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Metric MeasureTheory Set Topology Filter
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
local notation "B" => ball (0 : Plane)
local notation "K" => closedBall (0 : Plane)
local notation "μ" => fun t : ℝ => volume.restrict (B t)

variable {p : ℝ≥0∞} {r : ℝ}

/-- Multiplication of a scalar field with one weak derivative by a
C¹ vector coefficient. The hypotheses on the scalar derivative use
the same tests as the graph estimate in §2. -/
theorem jo_weak_product {h g : Plane → ℝ} {a : Plane → V}
    (hp : 1 ≤ p) (v : Plane) (hh : ContinuousOn h (K r)) (hg : MemLp g p (μ r))
    (ha : ∀ x ∈ K r, ContDiffAt ℝ 1 a x)
    (hw : ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ B r →
      (∫ x in B r, g x * ψ x) = -(∫ x in B r, h x * D ψ x v)) :
    let T := fun x => g x • a x + h x • D a x v
    MemLp T p (μ r) ∧
      ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B r →
      (∫ x in B r, φ x • T x) = -(∫ x in B r, D φ x v • (h x • a x)) := by
  intro T
  have hc : ContinuousOn a (K r) := fun x hx => (ha x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun x => D a x v) (K r) := by
    intro x hx
    have h' := (ha x hx).fderiv_right (m := 0) (by decide)
    exact (h'.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hL : MemLp T p (μ r) :=
    (hg.smul (jo_disk_memLp hc ∞) (r := p)).add (jo_disk_memLp (hh.smul hd) p)
  refine ⟨hL, ?_⟩
  intro φ hφ hs ht
  have hi := jo_disk_integrable hp hL hφ.continuous.continuousOn
  have hdφ : Continuous (fun x => D φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi' : IntegrableOn (fun x => D φ x v • (h x • a x)) (B r) :=
    jo_disk_integrable hp (jo_disk_memLp (hh.smul hc) p) hdφ.continuousOn
  apply ext_inner_left ℝ
  intro w
  let L : V →L[ℝ] ℝ := InnerProductSpace.toDual ℝ V w
  let b := L ∘ a
  have hb (x) (hx : x ∈ K r) : ContDiffAt ℝ 1 b x :=
    L.contDiff.contDiffAt.comp x (ha x hx)
  obtain ⟨hψ, hsψ, htψ⟩ := jo_test_product hφ hs ht
    (fun x hx => hb x (ball_subset_closedBall hx))
  have hi₀ : IntegrableOn (fun x => g x * (φ * b) x) (B r) := by
    have : IsFiniteMeasure (μ r) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact MemLp.integrable hp (hg.smul (jo_disk_memLp hψ.continuous.continuousOn ∞))
  have hi₁ : IntegrableOn (fun x => h x * D (φ * b) x v) (B r) :=
    ((hh.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := v))).continuousOn).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  change L _ = L _
  rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hi', eq_neg_iff_add_eq_zero,
    ← integral_add (L.integrable_comp hi) (L.integrable_comp hi')]
  refine Eq.trans ?_ (eq_neg_iff_add_eq_zero.mp (hw _ hψ hsψ htψ))
  rw [← integral_add hi₀ hi₁]
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hxa := (ha x (ball_subset_closedBall hx)).differentiableAt one_ne_zero
  have hxb := (hb x (ball_subset_closedBall hx)).differentiableAt one_ne_zero
  have hb' : D b x v = L (D a x v) := by
    rw [show D b x = _ from (L.hasFDerivAt.comp x hxa.hasFDerivAt).fderiv]
    rfl
  simp only [T, Pi.mul_apply, fderiv_mul (hφ.differentiable one_ne_zero x) hxb,
    add_apply, smul_apply, hb', map_smul, map_add, smul_eq_mul]
  unfold b
  simp only [Function.comp_apply]
  ring

end RemovableSingularityLean.LocalGeometry
