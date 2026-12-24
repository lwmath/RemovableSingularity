/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.Foundations.Integrand
import RemovableSingularityLean.LocalGeometry.ChartConnectionField

/-!
# Horizontal and vertical derivatives in Euclidean space

§2. The tangent trivialization in the model space is
constant. The Levi-Civita connection annihilates its constant sections, so
the two slot operators agree with ordinary partial derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set CovariantDerivative
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace

local notation "I₃" => 𝓘(ℝ, E3)
local notation "e₀" => OpenPartialHomeomorph.refl E3

private theorem contMDiffOn_refl :
    ContMDiffOn I₃ I₃ ∞ e₀ (e₀).source :=
  contMDiffOn_id

private theorem chartLift_refl (x v : E3) : chartLift e₀ x v = v := by
  change mfderiv I₃ I₃ id x v = _
  erw [mfderiv_id]
  rfl

private theorem chartMetric_refl :
    chartMetric e₀ = fun _ => ContinuousLinearMap.id ℝ E3 := by
  funext x
  ext1 v
  apply ext_inner_right ℝ
  intro w
  rw [inner_chartMetric, chartLift_refl, chartLift_refl]
  rfl

private theorem chartConnection_refl (x u v : E3) : chartConnection e₀ x u v = 0 := by
  rw [chartConnection_apply, chartMetric_refl]
  simp

private theorem chartField_refl (v : E3) : chartField e₀ (fun _ => v) = fun _ => v := by
  funext x
  exact (chartField_apply contMDiffOn_refl contMDiffOn_refl (mem_univ x) (fun _ => v)).trans
    (chartLift_refl x v)

/-- Euclidean constant vector fields are parallel. -/
theorem leviCivita_const_euclidean (x u v : E3) :
    leviCivitaConnection I₃ E3 (fun _ => v) x u = 0 := by
  have h := leviCivita_chartField_const contMDiffOn_refl contMDiffOn_refl (mem_univ x) u v
  rw [chartField_refl, chartLift_refl, chartConnection_refl, map_zero] at h
  exact h

/-- The extension obtained from the tangent trivialization in Euclidean space
is the constant field on the whole model. -/
theorem extend_euclidean {x : E3} (v : E3) :
    FiberBundle.extend (E := TangentSpace I₃) (x := x) E3 v = fun _ => v := by
  funext y
  have hy : y ∈ (trivializationAt E3 (TangentSpace I₃) x).baseSet := mem_univ y
  unfold FiberBundle.extend
  erw [← Trivialization.symmL_apply (R := ℝ) _ hy, TangentBundle.symmL_model_space,
    trivializationAt_model_space_apply]
  rfl

/-- On Euclidean space the horizontal slot derivative is a position derivative. -/
theorem horizontal_euclidean (i : Fin 3) (f : SlotFunction E3)
    (x n : E3) (w : Fin 3 → E3) :
    horizontal i f x n w = fderiv ℝ (fun y : E3 => f y n w) x (w i) := by
  unfold horizontal
  dsimp only
  simp only [extend_euclidean, leviCivita_const_euclidean, mvfderiv_eq_fderiv]
  erw [show ((0 : TangentSpace I₃ x), fun _ : Fin 3 => (0 : TangentSpace I₃ x)) = 0 from rfl,
    map_zero, sub_zero]
  rfl

/-- On Euclidean space the vertical slot derivative is a fiber derivative. -/
theorem vertical_euclidean (i : Fin 3) (f : SlotFunction E3)
    (x n : E3) (w : Fin 3 → E3) :
    vertical i f x n w = fderiv ℝ (fun z : E3 => f x z w) n (w i) := by
  rfl

end RemovableSingularityLean.LocalGeometry

end
