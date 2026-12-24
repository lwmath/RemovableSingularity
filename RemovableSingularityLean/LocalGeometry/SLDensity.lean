/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.GBJetTrace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Graph density and the nondivergence coefficients

§2. Differentiate the density on the product of base, height
and slope. The normal component of the mixed trace follows from Euler's
identity differentiated at fixed area vector. This accounts for the
height derivative and the term linear in the slope simultaneously.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Filter Topology Metric Set InnerProductSpace RemovalCriteria ContinuousLinearMap
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "Joint" => (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ

private theorem density_mixed_euler {F : E3 → E3 → ℝ} {x N : E3}
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ContDiffAt ℝ 2 (Function.uncurry F) (x, N)) (v : E3) :
    fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, N) (v, 0) (0, N) =
      fderiv ℝ (Function.uncurry F) (x, N) (v, 0) := by
  have he : (fun y => fderiv ℝ (Function.uncurry F) (y, N) (0, N)) =ᶠ[𝓝 x]
      fun y => F y N := by
    have hc : ContinuousAt (fun y : E3 => (y, N)) x :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hh, hc.eventually (hf.eventually (by simp))] with y hy hfy
    have hd := (hfy.differentiableAt (by decide)).hasFDerivAt.comp N
      ((hasFDerivAt_const (𝕜 := ℝ) y N).prodMk (hasFDerivAt_id N))
    have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
    rw [one_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    change F y (t • N) = t * F y N
    rw [hy, abs_of_pos ht]
  have hx := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) N x)
  have hd := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x hx
  have hl := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0 : E3), N) x)
  have hr := (hf.differentiableAt (by decide)).hasFDerivAt.comp x hx
  have h := DFunLike.congr_fun ((hl.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))).trans hr.fderiv) v
  simpa using h

private theorem density_frame_trace {i : Plane →ₗᵢ[ℝ] E3} {n : E3}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0) (H : Joint) :
    (∑ k, H (b₃ k, 0) (0, b₃ k)) =
      (∑ k, H (i (e k), 0) (0, i (e k))) + H (n, 0) (0, n) := by
  let a := i ∘ (e)
  have ha : Orthonormal ℝ a := (e).orthonormal.comp_linearIsometry i
  have hna (k) : ⟪n, a k⟫ = 0 := hi _
  have han (k) : ⟪a k, n⟫ = 0 := (real_inner_comm n _).trans (hna k)
  let w : Fin 3 → E3 := ![a 0, a 1, n]
  have hw : Orthonormal ℝ w := by
    refine orthonormal_iff_ite.mpr fun k l => ?_
    fin_cases k <;> fin_cases l <;>
      simp [w, orthonormal_iff_ite.mp ha, hna, han, hn, ha.1]
  let b := OrthonormalBasis.mk hw
    (hw.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let B := ((compL ℝ E3 (E3 × E3) ℝ).flip (inr ℝ E3 E3)).comp (H.comp (inl ℝ E3 E3))
  let T := ((toDual ℝ E3).symm.toContinuousLinearMap.comp B).toLinearMap
  have he (v : E3) : ⟪v, T v⟫ = H (v, 0) (0, v) := by
    rw [real_inner_comm]
    exact toDual_symm_apply
  have h := (T.trace_eq_sum_inner b₃).symm.trans (T.trace_eq_sum_inner b)
  simp only [he, b, OrthonormalBasis.coe_mk] at h
  rw [h, Fin.sum_univ_three, Fin.sum_univ_two]
  rfl

private theorem density_affine {F : E3 × E3 → ℝ} {J : Jet} {q n : E3}
    {i : Plane →ₗᵢ[ℝ] E3} {t : ℝ}
    (hf : ContDiffAt ℝ 2 F (q + t • (i J.1 + J.2.1 • n), n - i J.2.2)) :
    let T := fun p : Jet => (q + t • (i p.1 + p.2.1 • n), n - i p.2.2)
    let D := fun p : Jet => (t • (i p.1 + p.2.1 • n), -i p.2.2)
    (∀ v, fderiv ℝ (F ∘ T) J v = fderiv ℝ F (T J) (D v)) ∧
    ∀ v w, fderiv ℝ (fderiv ℝ (F ∘ T)) J v w =
      fderiv ℝ (fderiv ℝ F) (T J) (D v) (D w) := by
  intro T D
  let X := fst ℝ Plane (ℝ × Plane)
  let Y := snd ℝ Plane (ℝ × Plane)
  let A : Jet →L[ℝ] E3 × E3 :=
    (t • (i.toContinuousLinearMap.comp X + ((fst ℝ ℝ Plane).comp Y).smulRight n)).prod
      (-(i.toContinuousLinearMap.comp ((snd ℝ ℝ Plane).comp Y)))
  have he : T = fun z => (q, n) + A z := by
    funext z
    change (_, n - i z.2.2) = (_, n + -i z.2.2)
    rw [sub_eq_add_neg]
    rfl
  have hc : ContDiffAt ℝ 2 T J := by
    rw [he]
    exact contDiffAt_const.add A.contDiff.contDiffAt
  have hd : fderiv ℝ T = fun _ => A := by
    rw [he]
    exact funext fun _ => (A.hasFDerivAt.const_add (q, n)).fderiv
  have hF : ContDiffAt ℝ 2 F (T J) := hf
  constructor
  · intro v
    rw [fderiv_comp _ (hF.differentiableAt (by decide)) (hc.differentiableAt (by decide)), hd]
    rfl
  · intro v w
    rw [fderiv_fderiv_comp_apply hF hc, hd, fderiv_fun_const]
    change _ + fderiv ℝ F (T J) 0 = _
    rw [map_zero, add_zero]
    rfl

/-- For every jet in the chart, the slope Hessian and full forcing term
of the graph density give the ambient coefficients used in the stationary
equation. The rescaling factor occurs only in the forcing term. -/
theorem graphbound_density_coefficients {F : E3 → E3 → ℝ}
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    {q n : E3} {t : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    (J : Jet) (hp : q + t • (i J.1 + J.2.1 • n) ∈ Ω) :
    let L := fun p : Jet => F (q + t • (i p.1 + p.2.1 • n)) (n - i p.2.2)
    let x := q + t • (i J.1 + J.2.1 • n)
    let N := n - i J.2.2
    let P := fderiv ℝ (fderiv ℝ (F x)) N
    let H := fderiv ℝ (fderiv ℝ L) J
    (∀ a b, H (0, 0, e a) (0, 0, e b) = P (i (e a)) (i (e b))) ∧
    fderiv ℝ L J (0, 1, 0) - (∑ k, H (e k, 0, 0) (0, 0, e k)) -
      H (0, 1, 0) (0, 0, J.2.2) = t * mixedNormalTrace F x N := by
  intro L x N P H
  have hN : N ≠ 0 := by
    have hu : ⟪n, N⟫ = 1 := by
      unfold N
      rw [inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, sub_zero]
    intro hz
    rw [hz, inner_zero_right] at hu
    exact zero_ne_one hu
  have hc : ContDiffAt ℝ 2 (Function.uncurry F) (x, N) :=
    (hf x hp N hN).of_le (by decide)
  let A := fderiv ℝ (Function.uncurry F) (x, N)
  let B := fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, N)
  let D := fun p : Jet => (t • (i p.1 + p.2.1 • n), -i p.2.2)
  have h : (∀ v, fderiv ℝ L J v = A (D v)) ∧ ∀ v w, H v w = B (D v) (D w) :=
    density_affine (q := q) (n := n) (i := i) (t := t) (J := J) hc
  have hs (w) : D (0, 0, w) = -(0, i w) := by simp [D]
  have hy (w) : D (w, 0, 0) = t • (i w, 0) := by simp [D]
  have hz : D (0, 1, 0) = t • (n, 0) := by simp [D]
  constructor
  · intro a b
    simp only [h.2, hs, map_neg, neg_apply, neg_neg]
    exact (chart_vertical_hessian hc _ _).symm
  · have he : A (n, 0) = B (n, 0) (0, n) - B (n, 0) (0, i J.2.2) := by
      have hh' : ∀ᶠ y in 𝓝 x, ∀ (z : E3) (s : ℝ), F y (s • z) = |s| * F y z :=
        (isOpen_ball.eventually_mem hp).mono hh
      have hN' : ((0 : E3), N) = (0, n) - (0, i J.2.2) := by simp [N]
      have hv : B (n, 0) (0, N) = A (n, 0) := density_mixed_euler hh' hc n
      rw [← hv, hN', map_sub]
    have ht : mixedNormalTrace F x N =
        (∑ k, B (i (e k), 0) (0, i (e k))) + B (n, 0) (0, n) :=
      (graphbound_trace_identity hc).trans (density_frame_trace hn hi B)
    simp only [h.1, h.2, hy, hz, hs, map_smul, map_neg, smul_apply, smul_eq_mul, he, ht,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring

end RemovableSingularityLean.LocalGeometry
