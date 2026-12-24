/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
public import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Variation of the fiber Hessian in a parallel frame

§5. The velocity of each parallel frame vector is radial
in the normal sphere. Homogeneity annihilates both frame terms, leaving
the joint derivative in position and normal evaluated on the fixed frame.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Filter Topology LocalGeometry RemovalCriteria

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Variation of the ambient fiber Hessian restricted to the given frame. -/
@[expose] noncomputable def fluxFrameChange (F : E3 → E3 → ℝ) (x n : E3)
    (e : Fin 2 → E3) (u w : E3) : Mat :=
  Matrix.of fun i j => fderiv ℝ (joP F) (x,n) (u,w) (e i) (e j)

variable {F : E3 → E3 → ℝ} {x n : E3}

theorem flux_frame_change_symm (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (e : Fin 2 → E3) (u w : E3) : (fluxFrameChange F x n e u w).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have he : (fun z => joP F z (e j) (e i)) =ᶠ[𝓝 (x,n)] fun z => joP F z (e i) (e j) := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact joP_symmetric hz _ _
  have h (a b : Fin 2) :=
    ((joP_diff hg).hasFDerivAt.clm_apply (hasFDerivAt_const (e a) (x,n))).clm_apply
      (hasFDerivAt_const (e b) (x,n))
  simpa [fluxFrameChange] using congrArg (fun T : (E3 × E3) →L[ℝ] ℝ => T (u,w))
    ((h j i).unique ((h i j).congr_of_eventuallyEq he))

theorem flux_parallel_frame {e : Fin 2 → E3} {u w : E3} {X N : ℝ → E3}
    {E : ℝ → Fin 2 → E3} (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hx : X 0 = x) (hn : N 0 = n) (he : E 0 = e)
    (hX : HasDerivAt X u 0) (hN : HasDerivAt N w 0)
    (hE : ∀ i, ∃ c : ℝ, HasDerivAt (fun t => E t i) (c • n) 0) :
    ∀ i j, HasDerivAt (fun t => frameHessian (F (X t)) (N t) (E t) i j)
      (fluxFrameChange F x n e u w i j) 0 := by
  intro i j
  obtain ⟨a, ha⟩ := hE i
  obtain ⟨b, hb⟩ := hE j
  have hp := (joP_diff hg).hasFDerivAt.comp_hasDerivAt_of_eq (l := joP F) 0
    (hX.prodMk hN) (Prod.ext hx.symm hn.symm)
  change HasDerivAt (fun t => joP F (X t,N t) (E t i) (E t j))
    (fderiv ℝ (joP F) (x,n) (u,w) (e i) (e j)) 0
  simpa only [Function.comp_apply, hx, hn, he, add_apply, map_smul, smul_apply,
    (joP_radial hg hh (e j)).1, (joP_radial hg hh (e i)).2, smul_zero, add_zero]
    using (hp.clm_apply ha).clm_apply hb

end RemovableSingularityLean.IntrinsicFlux
