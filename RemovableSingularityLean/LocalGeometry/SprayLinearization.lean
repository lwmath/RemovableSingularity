/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SurfaceGaussRatio
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module

/-!
# Linearizing the geodesic vector field

§2. Differentiate the Christoffel term along a curve, allowing both
vectors to move. Put the varying Jacobi field in the first Hessian slot, so
that the third derivatives cancel by symmetry of the second derivative of Du.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ
local notation "Hess" => E →L[ℝ] (E →L[ℝ] ℝ)

variable {u : E → ℝ}

/-- Positional derivative of the connection term applied to a pair of fixed vectors. -/
@[expose] noncomputable def graphGammaBase (u : E → ℝ) (x j v w : E) : E :=
  let p := fderiv ℝ u x
  let H := fderiv ℝ (fderiv ℝ u)
  H x w v • fderiv ℝ graphRieszRatio p (H x j) +
    fderiv ℝ H x j w v • graphRieszRatio p

theorem graphGamma_comm (hu : ContDiff ℝ ∞ u) (x v w : E) :
    graphGamma u (x, v) w = graphGamma u (x, w) v :=
  graphConnection_symmetric (hu.contDiffAt.of_le (by simp)) v w

theorem hasDerivWithinAt_graphGamma_apply (hu : ContDiff ℝ ∞ u)
    {x v w : ℝ → E} {j b c : E} {t : ℝ} {S : Set ℝ}
    (hx : HasDerivWithinAt x j S t) (hv : HasDerivWithinAt v b S t)
    (hw : HasDerivWithinAt w c S t) :
    HasDerivWithinAt (fun s => graphGamma u (x s, v s) (w s))
      (graphGammaBase u (x t) j (v t) (w t) + graphGamma u (x t, w t) b +
        graphGamma u (x t, v t) c) S t := by
  have hp := hu.fderiv_right (m := ∞) (by simp)
  have hh := hp.fderiv_right (m := ∞) (by simp)
  have h₁ := (hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t hx
  have h₂ := (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt t hx
  have hR := (contDiff_graphRieszRatio.differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivWithinAt t h₁
  rw [show (fun s => graphGamma u (x s, v s) (w s)) =
      (fun s => graphGamma u (x s, w s) (v s)) from funext (fun _ => graphGamma_comm hu _ _ _),
    graphGamma_comm hu (x t) (v t) c]
  refine (((h₂.clm_apply hw).clm_apply hv).smul hR).congr_deriv ?_
  simp only [graphGammaBase, graphGamma, graphConnection_apply, Function.comp_apply,
    add_apply, add_smul]
  abel

theorem fderiv_graphSpray (hu : ContDiff ℝ ∞ u) (x v j b : E) :
    fderiv ℝ (graphSpray u) (x, v) (j, b) =
      (b, -(graphGammaBase u x j v v + graphGamma u (x, v) b + graphGamma u (x, v) b)) := by
  let z := fun t : ℝ => (x + t • j, v + t • b)
  have hx : HasDerivAt (fun t : ℝ => x + t • j) j 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const j).const_add x
  have hv : HasDerivAt (fun t : ℝ => v + t • b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add v
  have hz : HasDerivAt z (j, b) 0 := hx.prodMk hv
  have h0 : (x, v) = z 0 := by simp [z]
  have h := ((contDiff_graphSpray hu).differentiable (by simp) (x, v)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hz h0
  have hΓ := (hasDerivWithinAt_graphGamma_apply hu (S := univ) hx.hasDerivWithinAt
    hv.hasDerivWithinAt hv.hasDerivWithinAt).hasDerivAt univ_mem
  simp only [zero_smul, add_zero] at hΓ
  exact h.unique (hv.prodMk hΓ.neg)

/-- The third derivatives cancel in the antisymmetric part of the connection
derivative. The two quadratic connection terms complete the curvature expression. -/
theorem graphGamma_curvature (hu : ContDiff ℝ ∞ u) (x v j : E) :
    let p := fderiv ℝ u x
    let H := fderiv ℝ (fderiv ℝ u) x
    let R := graphRieszRatio p
    let G := graphGamma u (x, v)
    graphGammaBase u x j v v - graphGammaBase u x v v j +
        graphGamma u (x, j) (G v) - G (G j) =
      H v v • (fderiv ℝ graphRieszRatio p (H j) + H j R • R) -
        H v j • (fderiv ℝ graphRieszRatio p (H v) + H v R • R) := by
  have hp := hu.fderiv_right (m := ∞) (by simp)
  have he := hp.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp) j v
  have hh := hu.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp) j v
  simp only [graphGammaBase, graphGamma, graphConnection_apply, he, hh, map_smul]
  module

end RemovableSingularityLean.LocalGeometry
