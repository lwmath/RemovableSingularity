/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBJetTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The right side with the lower Hessian held fixed

§2. Write the scalar function b − a : T using the joint Hessian
of the ambient integrand. The shift and scale are the same in both jets.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

local notation "Jet" => ℝ × Plane
local notation "Hess" => Plane →L[ℝ] Plane →L[ℝ] ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- At fixed base y, the ambient arguments depend affinely on height and slope. -/
@[expose] noncomputable def dtArguments (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3)
    (y : Plane) (p : Jet) : E3 × E3 :=
  (q + t • (i y + p.1 • n), n - i p.2)

/-- The residual b − a : T, with no derivative falling on T. -/
@[expose] noncomputable def dtResidual (F : E3 → E3 → ℝ) (q n : E3) (t : ℝ)
    (i : Plane →ₗᵢ[ℝ] E3) (y : Plane) (T : Hess) (p : Jet) : ℝ :=
  let J := D (D (Function.uncurry F)) (dtArguments q n t i y p)
  t * (∑ k, J (b₃ k, 0) (0, b₃ k)) -
    ∑ a, ∑ b, J (0, i (e a)) (0, i (e b)) * T (e a) (e b)

variable {F : E3 → E3 → ℝ} {q n : E3} {t : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
  {y : Plane} {T : Hess} {p : Jet}

theorem dt_arguments_smooth (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (y : Plane) :
    ContDiff ℝ 1 (dtArguments q n t i y) := by
  exact (contDiff_const.add ((contDiff_const.add
    (contDiff_fst.smul contDiff_const)).const_smul _)).prodMk
      (contDiff_const.sub (i.toContinuousLinearMap.contDiff.comp contDiff_snd))

theorem dt_residual_regular
    (h : ContDiffAt ℝ 3 (Function.uncurry F) (dtArguments q n t i y p)) (T : Hess) :
    ContDiffAt ℝ 1 (dtResidual F q n t i y T) p ∧
    let z := dtArguments q n t i y p
    dtResidual F q n t i y T p = t * mixedNormalTrace F z.1 z.2 -
      ∑ a, ∑ b, D (D (F z.1)) z.2 (i (e a)) (i (e b)) * T (e a) (e b) := by
  let Z := dtArguments q n t i y
  let J := D (D (Function.uncurry F))
  have hc : ContDiffAt ℝ 1 (fun s => J (Z s)) p :=
    (((h.fderiv_right (m := 2) le_rfl).fderiv_right (m := 1) le_rfl).comp
      (f := Z) p (dt_arguments_smooth q n t i y).contDiffAt)
  have he (v w : E3 × E3) : ContDiffAt ℝ 1 (fun s => J (Z s) v w) p :=
    (hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  constructor
  · exact (contDiffAt_const.mul (ContDiffAt.sum
      (f := fun k s => J (Z s) (b₃ k, 0) (0, b₃ k)) fun _ _ => he _ _)).sub
        (ContDiffAt.sum (f := fun a s => ∑ b, J (Z s) (0, i (e a)) (0, i (e b)) *
          T (e a) (e b)) fun a _ => ContDiffAt.sum (f := fun b s =>
            J (Z s) (0, i (e a)) (0, i (e b)) * T (e a) (e b))
              fun _ _ => (he _ _).mul contDiffAt_const)
  · intro z
    have hh : ContDiffAt ℝ 2 (Function.uncurry F) (z.1, z.2) := h.of_le (by decide)
    rw [graphbound_trace_identity hh]
    have hP (v w : E3) : D (D (F z.1)) z.2 v w = J z (0, v) (0, w) :=
      chart_vertical_hessian hh v w
    simp only [hP]
    rfl

end RemovableSingularityLean.LocalGeometry
