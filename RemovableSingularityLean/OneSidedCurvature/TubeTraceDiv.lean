/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.RemovalCriteria.StrongEquation
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.JOShapeSpeed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Ambient divergence and the projected anisotropic trace

§4. The fibre Hessian annihilates both radial slots.
Consequently the weighted trace depends only on the tangent block,
and the derivative of any normal extension gives the same contribution.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry RemovalCriteria InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : E3 → E3 → ℝ} {x : E3}

private theorem tube_trace_input {A : E3 →L[ℝ] E3} {n : E3}
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) :
    (∑ i, joP F (x,n) (A.comp (svProj n) (b₃ i)) (b₃ i)) =
      ∑ i, joP F (x,n) (A (b₃ i)) (b₃ i) := by
  let T := joP F (x,n) (A n)
  have hz : (∑ i, ⟪n,b₃ i⟫ * T (b₃ i)) = 0 := by
    refine Eq.trans (b := T n) ?_ (joP_radial hf hh (A n)).2
    conv_rhs => rw [← (b₃).sum_repr' n, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]
  change (∑ i, joP F (x,n) (A (b₃ i - ⟪n,b₃ i⟫ • n)) (b₃ i)) = _
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, Finset.sum_sub_distrib]
  exact sub_eq_self.mpr hz

/-- Projecting the input and output of the shape difference leaves its
anisotropic trace unchanged. -/
theorem tube_trace_project {A : E3 →L[ℝ] E3} {n : E3}
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) :
    (∑ i, joP F (x,n) (((svProj n).comp A).comp (svProj n) (b₃ i)) (b₃ i)) =
      ∑ i, joP F (x,n) (A (b₃ i)) (b₃ i) := by
  rw [tube_trace_input hf hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  change joP F (x,n) (A (b₃ i) - ⟪n,A (b₃ i)⟫ • n) (b₃ i) = _
  rw [map_sub, map_smul, sub_apply, smul_apply, (joP_radial hf hh (b₃ i)).1,
    smul_zero, sub_zero]

private theorem tube_normal_split {N : E3 → E3}
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,N x))
    (hd : DifferentiableAt ℝ N x) (v : E3) :
    D (cahnHoffman F N) x v =
      D (fun y => gradient (F y) (N x)) x v + D (gradient (F x)) (N x) (D N x v) := by
  let G := fun p : E3 × E3 => gradient (F p.1) p.2
  have ha : ContDiffAt ℝ 3 (Function.uncurry (fun p : E3 × E3 => F p.1)) ((x,N x),N x) :=
    hf.comp (f := fun z : (E3 × E3) × E3 => (z.1.1,z.2)) ((x,N x),N x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hc : ContDiffAt ℝ 1 G (x,N x) :=
    (toDual ℝ E3).symm.contDiff.contDiffAt.comp _ (ha.fderiv contDiffAt_snd (by decide))
  have hg := (hc.differentiableAt one_ne_zero).hasFDerivAt
  have h := hg.comp (f := fun y => (y,N y)) x ((hasFDerivAt_id x).prodMk hd.hasFDerivAt)
  have h₁ := hg.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (N x))
  have h₂ := hg.comp (N x) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (N x))
  change D (G ∘ fun y => (y,N y)) x v =
    D (G ∘ fun y => (y,N x)) x v + D (G ∘ fun z => (x,z)) (N x) (D N x v)
  rw [h.fderiv, h₁.fderiv, h₂.fderiv, comp_apply, comp_apply, comp_apply,
    inl_apply, inr_apply, ← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  rfl

/-- The ambient Cahn–Hoffman divergence splits into the mixed trace
and the fibre Hessian paired with the tangential normal derivative. -/
theorem tube_trace_div {N : E3 → E3}
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hd : DifferentiableAt ℝ N x) :
    ambientDiv (cahnHoffman F N) x = joH F (x,N x) +
      ∑ i, joP F (x,N x) ((D N x).comp (svProj (N x)) (b₃ i)) (b₃ i) := by
  have hc : ContDiffAt ℝ 2 (F x) (N x) :=
    (hf.comp (f := fun z => (x,z)) (N x) (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by decide)
  rw [tube_trace_input hf hh, ambientDiv, joH, mixedNormalTrace]
  simp only [tube_normal_split hf hd, inner_add_right, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, jo_grad_inner hc]
  rfl

end RemovableSingularityLean.OneSidedCurvature
