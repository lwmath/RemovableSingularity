/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowSystem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith

/-!
# Derivatives of the radial field in a polar chart

§5. Pull the radial velocity back by a local inverse of the
position map. The angular derivative recovers the velocity variation,
and the squared speed is constant along the radial curve.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

theorem flux_frame {S : Set E3} {I : Set ℝ} {A : ℝ × ℝ → E3 × E3} {t θ : ℝ}
    {G : E3 → ℝ × ℝ} (hA : MassFlowOn S A I) (ho : IsOpen I) (ht : t ∈ I)
    (hG : ContDiffAt ℝ 1 G (A (t, θ)).1) (h0 : G (A (t, θ)).1 = (t, θ))
    (hi : ∀ᶠ q in 𝓝 (t, θ), G (A q).1 = q) :
    let x := (A (t, θ)).1
    let V := (A (t, θ)).2
    let W := (massAngular A (t, θ)).1
    let e := fun y => (A (G y)).2
    DifferentiableAt ℝ e x ∧ ⟪fderiv ℝ e x V, V⟫ = 0 ∧
      fderiv ℝ e x W = (massAngular A (t, θ)).2 := by
  intro x V W e
  have ha := (hA t ht θ).2.differentiableAt one_ne_zero
  have he : DifferentiableAt ℝ e x := by
    have hc : DifferentiableAt ℝ A (G x) := by
      rw [show G x = (t, θ) from h0]
      exact ha
    exact (hc.comp x (hG.differentiableAt one_ne_zero)).snd
  have hlocal : (e ∘ fun q => (A q).1) =ᶠ[𝓝 (t, θ)] (fun q => (A q).2) :=
    hi.mono fun q h => congrArg (fun z => (A z).2) h
  refine ⟨he, ?_, ?_⟩
  · have hcurve : ContinuousAt (fun r => (r, θ)) t :=
      continuousAt_id.prodMk continuousAt_const
    have hr : HasDerivAt (e ∘ fun r => (A (r, θ)).1) (fderiv ℝ e x V) t :=
      he.hasFDerivAt.comp_hasDerivAt t (hA t ht θ).1.2.2.1
    have hV : HasDerivAt (fun r => (A (r, θ)).2) (fderiv ℝ e x V) t :=
      hr.congr_of_eventuallyEq (hcurve.eventually hlocal.symm)
    have hn := (hV.inner ℝ hV).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      ((ho.eventually_mem ht).mono fun s hs => by
        dsimp only
        rw [real_inner_self_eq_norm_sq, (hA s hs θ).1.2.1, one_pow]))
    change ⟪V, fderiv ℝ e x V⟫ + ⟪fderiv ℝ e x V, V⟫ = 0 at hn
    rw [← real_inner_comm V] at hn
    linarith only [hn]
  · have hcomp := (he.hasFDerivAt.comp (t, θ) ha.hasFDerivAt.fst).unique
      (ha.hasFDerivAt.snd.congr_of_eventuallyEq hlocal)
    exact DFunLike.congr_fun hcomp (0, 1)

end RemovableSingularityLean.IntrinsicFlux
