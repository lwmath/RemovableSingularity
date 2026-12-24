/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherWedge
public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.OneSidedCurvature.HigherConnectionWedge
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FinCases

/-!
# Weak exterior derivative of a covector paired with a differential

§5. Use the Riesz representative of the covector as the
second field in the weak connection identity. Its derivative represents
the covector derivative since the Riesz map is real linear.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open MeasureTheory Metric InnerProductSpace OneSidedCurvature
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0 : Plane)
local notation "D" => fderiv ℝ

theorem flux_weak_wedge {r R : ℝ} {f : Plane → E3 →L[ℝ] ℝ} {g : Plane → E3}
    {ψ : Plane → ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : ∀ x ∈ B R, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ B R, ContDiffAt ℝ 1 g x)
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ B r) :
    (∫ x in B r, ψ x * (D f x (e 0) (D g x (e 1)) - D f x (e 1) (D g x (e 0)))) =
      -(∫ x in B r, D ψ x (e 0) * f x (D g x (e 1)) - D ψ x (e 1) * f x (D g x (e 0))) := by
  let L : (E3 →L[ℝ] ℝ) →L[ℝ] E3 := (toDual ℝ E3).symm.toContinuousLinearMap
  have hL (v : E3) (a : E3 →L[ℝ] ℝ) : ⟪v,L a⟫ = a v :=
    (real_inner_comm (L a) v).trans toDual_symm_apply
  let E : Fin 2 → Plane → E3 := ![g, L ∘ f]
  have hE (i : Fin 2) (x) (hx : x ∈ B R) : ContDiffAt ℝ 1 (E i) x := by
    fin_cases i
    · exact hg x hx
    exact L.contDiff.contDiffAt.comp x (hf x hx)
  have hw := weak_connection_wedge hr hrR hE hψ hs ht
  rw [show E 0 = g from rfl, show E 1 = L ∘ f from rfl] at hw
  simp only [Function.comp_apply, hL] at hw
  refine Eq.trans ?_ hw
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  have hd := (hf x (ball_subset_ball hrR.le hx)).differentiableAt one_ne_zero
  rw [fderiv_comp x L.differentiableAt hd, L.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hL, hL]

end RemovableSingularityLean.IntrinsicFlux
