/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import RemovableSingularityLean.LocalGeometry.TangentNormal
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.FinCases

/-!
# Measurability of the gradient along the polar fan

§5. At points of relative differentiability, expand the
surface gradient in the frame dual to the radial and angular derivatives.
The coefficients are derivatives of the pullback on the parameter plane.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace Real

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

private theorem flux_polar_project {n u v : E3} (hn : ‖n‖ = 1)
    (hu : ⟪n, u⟫ = 0) (hv : ⟪n, v⟫ = 0)
    (h₁ : ⟪u, u⟫ = 1) (h₂ : ⟪u, v⟫ = 0) (h₃ : 0 < ⟪v, v⟫) (w : E3) :
    ⟪u, w⟫ • u + ⟪v, w⟫ • (⟪v, v⟫⁻¹ • v) = w - ⟪n, w⟫ • n := by
  let T : Fin 2 → E3 := ![u, ⟪v, v⟫⁻¹ • v]
  let Y : Fin 2 → E3 := ![u, v]
  have ht : ∀ i, ⟪n, T i⟫ = 0 := by
    intro i
    fin_cases i
    · exact hu
    · change ⟪n, ⟪v, v⟫⁻¹ • v⟫ = 0
      rw [real_inner_smul_right, hv, mul_zero]
  have hy : ∀ i, ⟪n, Y i⟫ = 0 := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
  have hd : ∀ i j, ⟪Y i, T j⟫ = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact h₁
    · change ⟪u, ⟪v, v⟫⁻¹ • v⟫ = 0
      rw [real_inner_smul_right, h₂, mul_zero]
    · exact (real_inner_comm _ _).trans h₂
    · change ⟪v, ⟪v, v⟫⁻¹ • v⟫ = 1
      rw [real_inner_smul_right, inv_mul_cancel₀ h₃.ne']
  have h := jo_dual_expand hn ht hy hd w
  rw [Fin.sum_univ_two] at h
  exact h

private theorem flux_polar_gradient {S : Set E3} {X : Q → E3} {q : Q} {f : E3 → ℝ}
    (hs : embedded_surface S) (hX : DifferentiableAt ℝ X q) (hm : ∀ᶠ z in 𝓝 q, X z ∈ S)
    (hf : DifferentiableWithinAt ℝ f S (X q))
    (hj : let L := D X q
          ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧ 0 < ⟪L (0,1), L (0,1)⟫) :
    let u := D X q (1,0)
    let v := D X q (0,1)
    D (f ∘ X) q (1,0) • u + D (f ∘ X) q (0,1) • (⟪v, v⟫⁻¹ • v) =
      gapBaseGradient S f (X q) := by
  intro u v
  obtain ⟨g, hg, he⟩ := exists_tangent_equation hs hm.self_of_nhds
  have hn := (gap_local_normal_eventually hg).self_of_nhds
  have ht (w : Q) : ⟪gapLocalNormal g (X q), D X q w⟫ = 0 := by
    apply (hn.2.2.2 _).mp
    have hz : g ∘ X =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      (hm.and (hX.continuousAt.eventually hg.2.2)).mono fun _ h => h.2.mp h.1
    have hc : ContDiffAt ℝ 2 g (X q) := hg.1.contDiffAt
    have hd := (hc.differentiableAt (by decide)).hasFDerivAt.comp q hX.hasFDerivAt
    have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q).congr_of_eventuallyEq hz
    exact DFunLike.congr_fun (hd.unique hzero) w
  have hpair (w : Q) : D (f ∘ X) q w = ⟪D X q w, gradientWithin f S (X q)⟫ := by
    rw [real_inner_comm, inner_gradientWithin_left,
      (hf.hasFDerivWithinAt.comp_hasFDerivAt q hX.hasFDerivAt hm).fderiv]
    rfl
  rw [gapBaseGradient, he, NormedSpace.normalize_eq_self_of_norm_eq_one hn.2.1, hpair, hpair]
  exact flux_polar_project hn.2.1 (ht (1,0)) (ht (0,1)) hj.1 hj.2.1 hj.2.2 _

theorem flux_gradient_measurable {S : Set E3} {d δ : ℝ} {A : Q → E3 × E3}
    {f : E3 → ℝ} {J : Set Q} (hs : embedded_surface S) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (hm : MeasurableSet J)
    (hsub : J ⊆ Ioo 0 (2 * d) ×ˢ Ioc (-π) π)
    (hj : ∀ q ∈ J, let L := D (fun y => (A y).1) q
      ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧ 0 < ⟪L (0,1), L (0,1)⟫)
    (hf : ∀ᵐ q ∂volume.restrict J, DifferentiableWithinAt ℝ f S (A q).1) :
    AEMeasurable (fun q => ‖gapBaseGradient S f (A q).1‖) (volume.restrict J) := by
  let X := fun q => (A q).1
  have hu := measurable_fderiv_apply_const ℝ X (1,0)
  have hv := measurable_fderiv_apply_const ℝ X (0,1)
  have hr := measurable_fderiv_apply_const ℝ (f ∘ X) (1,0)
  have ha := measurable_fderiv_apply_const ℝ (f ∘ X) (0,1)
  have hdual := (hv.inner (𝕜 := ℝ) hv).inv.smul hv
  refine ((hr.smul hu).add (ha.smul hdual)).norm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem hm, hf] with q hq hdiff
  have ht : q.1 ∈ Ioo (-δ) (2 * d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hsub hq).1.1, (hsub hq).1.2⟩
  have hc : DifferentiableAt ℝ X q := ((hA q.1 ht q.2).2.differentiableAt one_ne_zero).fst
  have hnear : ∀ᶠ z in 𝓝 q, X z ∈ S :=
    (continuousAt_fst.eventually (isOpen_Ioo.eventually_mem ht)).mono
      fun z hz => (hA z.1 hz z.2).1.1
  exact congrArg norm (flux_polar_gradient hs hc hnear hdiff (hj q hq))

end RemovableSingularityLean.IntrinsicFlux
