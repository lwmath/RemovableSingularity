/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTraceDiv
import RemovableSingularityLean.LocalGeometry.JODriftTrace
import RemovableSingularityLean.LocalGeometry.JORadial

/-!
# Stationarity in an orthonormal chart frame

§4. Split the ambient Cahn–Hoffman divergence into the
mixed trace and the weighted shape trace. In a frame adapted to the
surface the normal summand vanishes by radial annihilation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry RemovalCriteria ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The strong stationarity equation implies zero anisotropic curvature
in every orthonormal tangent frame. -/
theorem tube_aff_curvature {F : E3 → E3 → ℝ} {x : E3} {N : E3 → E3} {f : Fin 2 → E3}
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hd : DifferentiableAt ℝ N x) (hn : ‖N x‖ = 1)
    (hf : Orthonormal ℝ f) (ht : ∀ i, ⟪N x,f i⟫ = 0)
    (hdiv : ambientDiv (cahnHoffman F N) x = 0) :
    let A := (D N x).comp (svProj (N x))
    joCurvature F (x,N x) f (fun i => A (f i)) = 0 := by
  intro A
  let B := (joP F (x,N x)).comp A
  let H := ((compL ℝ (E3 × E3) E3 ℝ).flip (snd ℝ E3 E3)).comp (B.comp (fst ℝ E3 E3))
  have h : (∑ i, joP F (x,N x) (A (b₃ i)) (b₃ i)) =
      (∑ i, joP F (x,N x) (A (f i)) (f i)) + joP F (x,N x) (A (N x)) (N x) :=
    jo_frame_trace hn hf ht H
  rw [(joP_radial hg hh (A (N x))).2, add_zero] at h
  rw [tube_trace_div hg hh hd, h] at hdiv
  refine Eq.trans ?_ hdiv
  unfold joCurvature
  exact congrArg (joH F (x,N x) + ·)
    (Finset.sum_congr rfl fun i _ => joP_symmetric hg (f i) (A (f i)))

end RemovableSingularityLean.OneSidedCurvature
