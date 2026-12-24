/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOTranslateField
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Calculus
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame

/-!
# Gradient of the normal translation component

§2. The gradient is the shape applied to the ambient
translation. Its coordinate expression is continuous independently
of how the pointwise tangent orthonormal frames are selected.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Set Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

open MeasureTheory
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {φ : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

/-- The gradient is tangent and pairs correctly with both coordinate directions. -/
theorem jo_translate_gradient {A : E3 →L[ℝ] E3}
    (hN : ContDiffAt ℝ 1 N x)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A (N x) = 0) (a : E3) :
    ⟪A a, N x⟫ = 0 ∧
      ∀ i, D (fun y => ⟪a, N y⟫) x (b i) = ⟪A a, D X x (b i)⟫ := by
  refine ⟨by rw [hA, hz, inner_zero_right], fun i => ?_⟩
  rw [fderiv_inner_apply ℝ (differentiableAt_const a) (hN.differentiableAt one_ne_zero),
    fderiv_const_apply, zero_apply, inner_zero_left, add_zero, hA, hT]

theorem jo_translate_integrable {r : ℝ} {A : Plane → E3 →L[ℝ] E3}
    (hc : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 X x)
    (hi : ∀ x ∈ closedBall 0 r, Function.Injective (D X x))
    (hN : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 N x)
    (hn : ∀ x ∈ closedBall 0 r, ‖N x‖ = 1)
    (ht : ∀ x ∈ closedBall 0 r, ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 3 (Function.uncurry F) (X x, N x))
    (hT : ∀ x ∈ ball 0 r, ∀ i, A x (D X x (b i)) = D N x (b i))
    (hz : ∀ x ∈ ball 0 r, A x (N x) = 0)
    (a : E3) (hφ : ContDiff ℝ 1 φ) :
    IntegrableOn (fun x => ρ x * ∑ i, D φ x (b i) * joP F (Z x) (Y₀ i x) (A x a))
      (ball 0 r) := by
  let V := fun x => ∑ j, ⟪Y₀ j x, a⟫ • D N x (b j)
  let L := fun x => ρ x * ∑ i, D φ x (b i) * joP F (Z x) (Y₀ i x) (V x)
  have he x (hx : x ∈ ball 0 r) : V x = A x a := by
    have h := ball_subset_closedBall hx
    obtain ⟨_, hy, hd⟩ := jo_dual (hc x h) (hi x h) (ht x h)
    have h' := congrArg (A x) (jo_dual_expand (hn x h) (ht x h) hy hd a)
    simpa only [V, map_sum, map_smul, map_sub, hT x hx, hz x hx, smul_zero, sub_zero] using h'
  have hL : ContinuousOn L (closedBall 0 r) := by
    have hV : ContinuousOn V (closedBall 0 r) := by
      refine continuousOn_finsetSum _ fun j _ x hx => ?_
      have hY := (jo_dual (hc x hx) (hi x hx) (ht x hx)).1 j
      exact (((hY.inner ℝ (contDiffAt_const (c := a))).continuousAt).smul
        (((hN x hx).fderiv_right (m := 0) (by decide)).continuousAt.clm_apply
          continuousAt_const)).continuousWithinAt
    have hρ : ContinuousOn (joArea X) (closedBall 0 r) :=
      fun x hx => (jo_area_smooth (hc x hx) (hi x hx)).continuousAt.continuousWithinAt
    refine hρ.mul (continuousOn_finsetSum _ fun i _ x hx => ?_)
    exact ((hφ.continuous_fderiv one_ne_zero).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt.mul
      (((jo_fields_smooth (hc x hx) (hi x hx) (ht x hx) (hN x hx)
        (hg x hx)).2 i).continuousAt.continuousWithinAt.clm_apply (hV x hx))
  exact ((hL.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall).congr_fun (fun x hx => by simp only [L, he x hx]) measurableSet_ball

end RemovableSingularityLean.LocalGeometry
