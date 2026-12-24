/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVLocalize
public import RemovableSingularityLean.LocalGeometry.SVHessian
import Mathlib.Tactic.Ring

/-!
# Classical Jacobi operator on the oriented surface

§2. Use the projected relative derivative of the
tangential gradient to supply the Hessian columns in the
divergence-form operator. Check the formula in every chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M S W : Set E3} {N : E3 → E3} {X : Plane → E3} {F : E3 → E3 → ℝ}
variable {A : E3 → E3 →L[ℝ] E3} {f : E3 → Fin 2 → E3}
variable {x : Plane} {y : E3} {u : E3 → ℝ}
variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "a" => svShape M N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)

/-- The classical operator with shape and Hessian computed along the surface. -/
@[expose] noncomputable def svOperator (F : E3 → E3 → ℝ) (M : Set E3)
    (N : E3 → E3) (f : E3 → Fin 2 → E3) (u : E3 → ℝ) (y : E3) : ℝ :=
  let g := fun z => gapTangentialGradient M (N z) u z
  joJacobi F (y,N y) (f y) (fun i => svShape M N y (f y i)) (u y) (g y)
    (fun i => svProj (N y) (fderivWithin ℝ g M y (f y i)))

/-- The product rule term for a partition function in the classical pairing. -/
@[expose] noncomputable def svPairBoundary (F : E3 → E3 → ℝ) (M : Set E3)
    (N : E3 → E3) (u : E3 → ℝ) (y : E3) : E3 →L[ℝ] ℝ :=
  u y • (joP F (y,N y) (gapTangentialGradient M (N y) u y)).comp (svProj (N y))

local notation "Q₀" => (fun y => svQuadratic F M N f (y,svJet M N u y))
local notation "J₀" => svOperator F M N f u
local notation "C₁" => svPairBoundary F M N u

theorem sv_operator_chart (p : SVPatch M N) (hx : x ∈ ball 0 p.r) (hu : ContDiff ℝ 2 u)
    (ht : ∀ i, ⟪N (p.X x), f (p.X x) i⟫ = 0)
    {w : E3 → ℝ} {v : Plane → ℝ}
    (hv : v x = w (p.X x) ∧ svGrad p.X v x = svProj (N (p.X x)) (gradient w (p.X x))) :
    let y := p.X x
    let g := svGrad p.X (u ∘ p.X) x
    let H := svHess p.X (N ∘ p.X) (u ∘ p.X) x
    joArea p.X x * (w y * (Q₀ y + u y * J₀ y) + C₁ y (gradient w y)) =
      v x * (svForm F p.X (N ∘ p.X) (a ∘ p.X) (f ∘ p.X) (u ∘ p.X) x +
        joArea p.X x * u y * joJacobi F (y,N y) (f y) (fun i => a y (f y i))
          (u y) g (fun i => H (f y i))) +
        joArea p.X x * u y * joP F (y,N y) g (svGrad p.X v x) := by
  intro z g H
  have hj := sv_jet_chart p hx ((hu.differentiable (by decide) _).comp _
    ((p.hc _ (ball_subset_closedBall hx)).differentiableAt (by decide)))
  have hgrad : gapTangentialGradient M (N (p.X x)) u (p.X x) = g :=
    congrArg Prod.snd hj
  have hH (i) := sv_hessian p hx hu (ht i)
  have he : J₀ z = joJacobi F (z,N z) (f z) (fun i => a z (f z i))
      (u z) g (fun i => H (f z i)) := by
    simp only [svOperator, z, hgrad, hH, H]
  have hc : C₁ z (gradient w z) = u z * joP F (z,N z) g (svGrad p.X v x) := by
    rw [hv.2, ← hgrad]
    rfl
  rw [hc, he, hv.1]
  simp only [z, hj, g, svForm, svQuadratic, Function.comp_apply]
  ring

end RemovableSingularityLean.LocalGeometry
