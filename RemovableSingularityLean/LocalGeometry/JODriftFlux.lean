/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JOJoint
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Tangential divergence of the Jacobi flux

§2. Along surface curves in the two orthonormal
directions, take the trace of the ambient derivative of the actual
vector field P applied to the surface gradient. A normal component
in the derivative of the gradient makes no contribution.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

/-- Vector field dual to the covector obtained by pairing P with g. -/
@[expose] noncomputable def joFlux (F : E3 → E3 → ℝ) (z : E3 × E3) (g : E3) : E3 :=
  (toDual ℝ E3).symm ((joP F z).flip g)

variable {F : E3 → E3 → ℝ} {x n : E3}

/-- The vector flux is tangent, even before restricting its argument. -/
theorem jo_flux_tangent (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) (g : E3) :
    ⟪joFlux F (x, n) g, n⟫ = 0 := by
  rw [joFlux, toDual_symm_apply]
  exact (joP_radial hg hh g).1

/-- Trace of the derivative of the Jacobi flux along a pair of curves.
For a tangent orthonormal frame e, A is the differential of the unit
normal and B gives the covariant derivatives of the gradient. -/
theorem jo_flux_div (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x, n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    {e A B : Fin 2 → E3} {g : E3} {c : Fin 2 → ℝ}
    {Z : Fin 2 → ℝ → E3 × E3} {V : Fin 2 → ℝ → E3}
    (hz : ∀ i, Z i 0 = (x, n)) (hv : ∀ i, V i 0 = g)
    (hZ : ∀ i, HasDerivAt (Z i) (e i, A i) 0)
    (hV : ∀ i, HasDerivAt (V i) (B i + c i • n) 0) :
    (∑ i, ⟪e i, deriv (fun s => joFlux F (Z i s) (V i s)) 0⟫) =
      joDiv F (x, n) e A g B := by
  rw [joDiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let L := (flipₗᵢ ℝ E3 E3 ℝ).toContinuousLinearMap
  have hP := (joP_diff hg).hasFDerivAt.comp_hasDerivAt_of_eq (l := joP F) (f := Z i) 0
    (hZ i) (hz i).symm
  have hp := L.hasFDerivAt.comp_hasDerivAt (l := L) (f := joP F ∘ Z i) (0 : ℝ) hP
  let T := (toDual ℝ E3).symm.toContinuousLinearMap
  have hf := T.hasFDerivAt.comp_hasDerivAt (l := T) (0 : ℝ) (hp.clm_apply (hV i))
  have he := hf.deriv
  change deriv (fun s => joFlux F (Z i s) (V i s)) 0 = (toDual ℝ E3).symm
    (((fderiv ℝ (joP F) (x, n) (e i, A i)).flip (V i 0)) +
      (joP F (Z i 0)).flip (B i + c i • n)) at he
  rw [real_inner_comm, he, toDual_symm_apply, add_apply, flip_apply, flip_apply, hz, hv,
    map_add, map_smul, (joP_radial hg hh (e i)).2, smul_zero, add_zero]

end RemovableSingularityLean.LocalGeometry
