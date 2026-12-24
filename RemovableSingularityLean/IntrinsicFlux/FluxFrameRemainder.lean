/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOrientedFrame
import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Surface derivatives of a moving frame

§5. The frame equations are imposed only on the surface.
Differentiation on its tangent cone suffices to extract the rotation.
The remaining normal components are bounded by the normal derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Filter Topology

local notation "D" => fderiv ℝ

variable {S : Set E3} {x w : E3} {N : E3 → E3} {E : Fin 2 → E3 → E3}

private theorem flux_pair_on_surface {U V : E3 → E3} {c : ℝ} (hx : x ∈ S)
    (hw : w ∈ tangentConeAt ℝ S x) (hu : DifferentiableAt ℝ U x)
    (hv : DifferentiableAt ℝ V x) (h : ∀ᶠ y in 𝓝[S] x, ⟪U y,V y⟫ = c) :
    ⟪U x,D V x w⟫ + ⟪D U x w,V x⟫ = 0 := by
  have hc : HasFDerivWithinAt (fun y => ⟪U y,V y⟫) (0 : E3 →L[ℝ] ℝ) S x :=
    (hasFDerivAt_const c x).hasFDerivWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin hx)
  exact (hu.hasFDerivAt.inner ℝ hv.hasFDerivAt).hasFDerivWithinAt.unique_on hc hw

theorem flux_frame_remainder (hx : x ∈ S) (hw : w ∈ tangentConeAt ℝ S x)
    (hn : ‖N x‖ = 1) (hN : DifferentiableAt ℝ N x)
    (hd : ∀ i, DifferentiableAt ℝ (E i) x)
    (he : ∀ᶠ y in 𝓝[S] x, Orthonormal ℝ (fun i => E i y))
    (ht : ∀ᶠ y in 𝓝[S] x, ∀ i, ⟪N y,E i y⟫ = 0) :
    let m := ⟪D (E 0) x w,E 1 x⟫
    ∀ i : Fin 2, ‖D (E i) x w - m • ![E 1 x,-E 0 x] i‖ ≤ ‖D N x w‖ := by
  intro m i
  have hsk (j k) : ⟪D (E j) x w,E k x⟫ = -⟪D (E k) x w,E j x⟫ := by
    have h := flux_pair_on_surface hx hw (hd j) (hd k)
      (c := if j = k then 1 else 0) (he.mono fun _ hy => orthonormal_iff_ite.mp hy j k)
    rw [real_inner_comm _ (E j x)] at h
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have hz (j) : ⟪D (E j) x w,E j x⟫ = 0 := by linarith only [hsk j j]
  have hi := flux_pair_on_surface hx hw hN (hd i) (ht.mono fun _ hy => hy i)
  have hperp : ⟪N x,D (E i) x w + ⟪D N x w,E i x⟫ • N x⟫ = 0 := by
    rwa [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  have horth := he.self_of_nhdsWithin hx
  have ht' := ht.self_of_nhdsWithin hx
  have hs := jo_tangent_expansion hn horth ht' hperp
  simp only [inner_add_left,real_inner_smul_left,ht',mul_zero,add_zero,Fin.sum_univ_two] at hs
  have hspin : m • ![E 1 x,-E 0 x] i = D (E i) x w + ⟪D N x w,E i x⟫ • N x := by
    rw [← hs]
    fin_cases i
    · simp [m,hz]
    · simp [m,hz,hsk 1 0]
  rw [hspin,sub_add_cancel_left,norm_neg,norm_smul,hn,mul_one,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [horth.1 i,mul_one])

end RemovableSingularityLean.IntrinsicFlux
