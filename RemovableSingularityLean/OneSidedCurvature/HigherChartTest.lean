/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.TangentInverse
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Compact planar tests from ambient tests on a surface chart

§4. Extend the pullback by zero past the larger disk.
Its support is already confined to a compact part of the smaller disk
by the affine inverse. On the chart, pair the relative gradient with
the actual tangent directions of the parametrization.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
local notation "B" => ball (0 : Plane)

variable {X : Plane → E3} {Q : E3 →L[ℝ] Plane} {x : E3} {S : Set E3} {r R : ℝ}
    {ψ : E3 → ℝ} {φ : Plane → ℝ} {E : Fin 2 → Plane → E3}

/-- Compact support on the plane follows from the relative support
condition alone. No closedness of the entire surface is required. -/
theorem higher_chart_cutoff (hrR : r < R)
    (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y) (hm : ∀ y ∈ B R, X y ∈ S)
    (hq : ∀ y ∈ B R, Q (X y - x) = y) (hψ : ContDiff ℝ 1 ψ)
    (hsup : tsupport ψ ∩ S ⊆ X '' B r) :
    ∃ φ : Plane → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ B r ∧
      ∀ y ∈ B R, φ =ᶠ[𝓝 y] ψ ∘ X := by
  classical
  let φ := (B R).indicator (ψ ∘ X)
  let K := closedBall (0 : Plane) r ∩ X ⁻¹' tsupport ψ
  have hsub : closedBall (0 : Plane) r ⊆ B R := closedBall_subset_ball hrR
  have hX : ContinuousOn X (closedBall 0 r) :=
    fun y hy => (hc y (hsub hy)).continuousAt.continuousWithinAt
  have hk : IsClosed K := hX.preimage_isClosed_of_isClosed isClosed_closedBall (isClosed_tsupport ψ)
  have hsmall (y) (hy : y ∈ B R) (hz : X y ∈ tsupport ψ) : y ∈ B r := by
    obtain ⟨z, hz', he⟩ := hsup ⟨hz, hm y hy⟩
    have hzy : z = y := (hq z (ball_subset_ball hrR.le hz')).symm.trans
      ((congrArg (fun w => Q (w - x)) he).trans (hq y hy))
    exact hzy ▸ hz'
  have he (y) (hy : y ∈ B R) : φ =ᶠ[𝓝 y] ψ ∘ X :=
    (isOpen_ball.eventually_mem hy).mono fun _ hz => indicator_of_mem hz _
  have ht : tsupport φ ⊆ K := by
    refine closure_minimal ?_ hk
    intro y hy
    have hy' : y ∈ B R := by
      by_contra hn
      exact hy (indicator_of_notMem hn _)
    have hz : X y ∈ tsupport ψ :=
      subset_tsupport ψ (show ψ (X y) ≠ 0 from fun hz => hy ((he y hy').self_of_nhds.trans hz))
    exact ⟨ball_subset_closedBall (hsmall y hy' hz), hz⟩
  have hb : tsupport φ ⊆ B r := fun y hy => hsmall y (hsub (ht hy).1) (ht hy).2
  refine ⟨φ, contDiff_iff_contDiffAt.mpr ?_,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport φ)
      (ht.trans inter_subset_left), hb, he⟩
  intro y
  by_cases hy : y ∈ B R
  · exact (hψ.contDiffAt.comp y ((hc y hy).of_le (by decide))).congr_of_eventuallyEq (he y hy)
  exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp fun hz => hy (hsub (ht hz).1))

/-- The differential of a pullback pairs with the surface gradient
on every chart velocity, independently of the chosen relative derivative. -/
theorem higher_chart_deriv {y : Plane} (hs : embedded_surface S)
    (hc : DifferentiableAt ℝ X y) (hm : ∀ᶠ z in 𝓝 y, X z ∈ S)
    (hψ : DifferentiableAt ℝ ψ (X y)) (he : φ =ᶠ[𝓝 y] ψ ∘ X) (v : Plane) :
    D φ y v = ⟪gapBaseGradient S ψ (X y), D X y v⟫ := by
  have hd := (hψ.differentiableWithinAt (s := S)).hasFDerivWithinAt.comp_hasFDerivAt y
    hc.hasFDerivAt hm
  obtain ⟨f, hf, hn⟩ := exists_tangent_equation hs hm.self_of_nhds
  have ht := tangent_normal_deriv_zero hf hc hm v
  rw [(hd.congr_of_eventuallyEq he).fderiv, ContinuousLinearMap.comp_apply, gapBaseGradient,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_gapBaseNormal hs hm.self_of_nhds),
    hn, gapTangentialGradient, inner_sub_left, real_inner_smul_left, ht, mul_zero,
    sub_zero, inner_gradientWithin_left]

/-- A single planar test realizes the values and the two frame derivatives
of the ambient test everywhere on the larger coordinate disk. -/
theorem higher_chart_test (hrR : r < R) (hs : embedded_surface S)
    (hc : ∀ y ∈ B R, ContDiffAt ℝ 2 X y) (hm : ∀ y ∈ B R, X y ∈ S)
    (hq : ∀ y ∈ B R, Q (X y - x) = y)
    (hback : ∀ y ∈ B R, ∀ i, D X y (Q (E i y)) = E i y) (hψ : ContDiff ℝ 1 ψ)
    (hsup : tsupport ψ ∩ S ⊆ X '' B r) :
    ∃ φ : Plane → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ B r ∧
      ∀ y ∈ B R, φ =ᶠ[𝓝 y] ψ ∘ X ∧
        ∀ i, D φ y (Q (E i y)) = ⟪gapBaseGradient S ψ (X y), E i y⟫ := by
  obtain ⟨φ, hφ, hk, ht, he⟩ := higher_chart_cutoff hrR hc hm hq hψ hsup
  refine ⟨φ, hφ, hk, ht, fun y hy => ⟨he y hy, ?_⟩⟩
  intro i
  rw [higher_chart_deriv hs ((hc y hy).differentiableAt (by decide))
    ((isOpen_ball.eventually_mem hy).mono hm) (hψ.differentiable one_ne_zero _) (he y hy),
    hback y hy i]

end RemovableSingularityLean.OneSidedCurvature
