/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBWeak
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lower derivatives of a recentered graph

Interpret both classical derivatives as weak derivatives against tests
in the interior disk. Control their norms and the recentered height by
the given slope and Hessian bounds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology MeasureTheory Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {r K p : ℝ} {F φ : Plane → ℝ}

private theorem lower_disk_lp (hp : 0 < p) (hK : 0 ≤ K) (hc : ContinuousOn F (ball 0 r))
    (h : ∀ x ∈ ball (0 : Plane) r, |F x| ≤ K) :
    let μ := volume.restrict (ball (0 : Plane) r)
    MemLp F (ENNReal.ofReal p) μ ∧ lpNorm F (ENNReal.ofReal p) μ ≤ μ.real univ ^ p⁻¹ * K := by
  intro μ
  have : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : AEStronglyMeasurable F μ := hc.aestronglyMeasurable measurableSet_ball
  have hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs]
    exact h x hx
  refine ⟨MemLp.of_bound hm K hb, ?_⟩
  have hl := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hm hb
  rw [ENNReal.toReal_ofReal hp.le] at hl
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _))
    ENNReal.ofReal_ne_top) hl
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hK, toReal_eLpNorm] at h'

private theorem lower_disk_weak (v : Plane)
    (hF : ∀ x ∈ ball (0 : Plane) r, ContDiffAt ℝ 1 F x) (hφ : ContDiff ℝ 1 φ)
    (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ ball 0 r) :
    (∫ x in ball 0 r, fderiv ℝ F x v * φ x) = -(∫ x in ball 0 r, F x * fderiv ℝ φ x v) := by
  have hc : ContinuousOn F (tsupport φ) :=
    fun x hx => (hF x (ht hx)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun x => fderiv ℝ F x v) (tsupport φ) := by
    intro x hx
    have h := (hF x (ht hx)).fderiv_right (m := 0) (by norm_num)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint {g : Plane → ℝ} (hg : ContinuousOn g (tsupport φ))
      (hz : ∀ x ∉ tsupport φ, g x = 0) : Integrable g :=
    (hg.integrableOn_compact hs).integrable_of_forall_notMem_eq_zero hz
  have he (x) (hx : x ∉ tsupport φ) : fderiv ℝ F x v * φ x = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)
  have he' (x) (hx : x ∉ tsupport φ) : F x * fderiv ℝ φ x v = 0 := by
    have h : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
    simp [h]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => he x (mt (@ht x) hx)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => he' x (mt (@ht x) hx)),
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hint (hd.mul hφ.continuous.continuousOn) he) (hint (hc.mul hdφ.continuousOn) he')
      (hint (hc.mul hφ.continuous.continuousOn) fun x hx =>
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx))
      (fun x hx => (hF x (ht hx)).differentiableAt one_ne_zero)
      (fun x _ => hφ.differentiable one_ne_zero x), neg_neg]

/-- The order zero, one and two terms in §2, with classical
coordinate derivatives identified distributionally. -/
theorem graphbound_lower (hr : 0 < r) (hK : 0 < K) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Plane → ℝ,
      (∀ x ∈ ball (0 : Plane) r, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ ball (0 : Plane) r, ‖fderiv ℝ u x‖ ≤ K) →
      (∀ x ∈ ball (0 : Plane) r, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K) →
      let B := ball (0 : Plane) r
      let μ := volume.restrict B
      let q := ENNReal.ofReal p
      let U := fun x => u x - u 0
      (∀ x ∈ B, |U x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C) ∧
      MemLp U q μ ∧ lpNorm U q μ ≤ C ∧
      ∀ i j : Fin 2,
        let P := fun x => fderiv ℝ u x (e j)
        let H := fun x => fderiv ℝ (fderiv ℝ u) x (e i) (e j)
        MemLp P q μ ∧ lpNorm P q μ ≤ C ∧ MemLp H q μ ∧ lpNorm H q μ ≤ C ∧
        ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ B →
          (∫ x in B, P x * φ x) = -(∫ x in B, U x * fderiv ℝ φ x (e j)) ∧
          (∫ x in B, H x * φ x) = -(∫ x in B, P x * fderiv ℝ φ x (e i)) := by
  let L := max K (K * r)
  have hKL : K ≤ L := le_max_left _ _
  have hL : 0 ≤ L := hK.le.trans hKL
  let D := (volume.restrict (ball (0 : Plane) r)).real univ ^ p⁻¹ * L
  let C := max L D
  have hLC : L ≤ C := le_max_left _ _
  have hDC : D ≤ C := le_max_right _ _
  have hKC := hKL.trans hLC
  refine ⟨C, hL.trans hLC, ?_⟩
  intro u hu hb hh B μ q U
  have hU (x) (hx : x ∈ B) : ContDiffAt ℝ 1 U x :=
    ((hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).sub contDiffAt_const
  have hu' (x) (hx : x ∈ B) : |U x| ≤ L := by
    have h := (convex_ball (0 : Plane) r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := u) (fun z hz => (hu z hz).differentiableAt (by norm_num))
      hb (mem_ball_self hr) hx
    rw [sub_zero, Real.norm_eq_abs] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le hK.le).trans
      (le_max_right _ _))
  have hUc : ContinuousOn U B := fun x hx => (hU x hx).continuousAt.continuousWithinAt
  have hUl := lower_disk_lp hp hL hUc hu'
  refine ⟨fun x hx => ⟨(hu' x hx).trans hLC, (hb x hx).trans hKC, (hh x hx).trans hKC⟩,
    hUl.1, hUl.2.trans hDC, ?_⟩
  intro i j P H
  have hP (x) (hx : x ∈ B) : ContDiffAt ℝ 1 P x :=
    ((hu x hx).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hPc : ContinuousOn P B := fun x hx => (hP x hx).continuousAt.continuousWithinAt
  have hHc : ContinuousOn H B := by
    intro x hx
    have h := ((hu x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)
    exact ((h.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
  have hPl := lower_disk_lp hp hL hPc (by
    intro x hx
    have h := (fderiv ℝ u x).le_of_opNorm_le (hb x hx) (e j)
    rw [Real.norm_eq_abs, (e).orthonormal.1 j, mul_one] at h
    exact h.trans hKL)
  have hHl := lower_disk_lp hp hL hHc (by
    intro x hx
    have h := (fderiv ℝ (fderiv ℝ u) x (e i)).le_of_opNorm_le
      ((fderiv ℝ (fderiv ℝ u) x).le_of_opNorm_le (hh x hx) (e i)) (e j)
    rw [Real.norm_eq_abs, (e).orthonormal.1 i, (e).orthonormal.1 j, mul_one, mul_one] at h
    exact h.trans hKL)
  refine ⟨hPl.1, hPl.2.trans hDC, hHl.1, hHl.2.trans hDC, ?_⟩
  intro φ hφ hs ht
  constructor
  · simpa only [U, P, fderiv_sub_const] using lower_disk_weak (e j) hU hφ hs ht
  · refine Eq.trans ?_ (lower_disk_weak (e i) hP hφ hs ht)
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    have hd := ((hu x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hder := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (e j) x)
    dsimp only [P, H]
    rw [hder.fderiv]
    simp

end RemovableSingularityLean.LocalGeometry
