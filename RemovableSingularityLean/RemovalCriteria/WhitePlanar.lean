/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteEquation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# The planar nondivergence equation on a normalized graph

§2 and §3. The normal area vector is the gradient of
the defining function. Contraction of the ambient vertical Hessian
against its derivative uses only the two coordinates in the base.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set InnerProductSpace LocalGeometry ContinuousLinearMap
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ
variable {i : Plane →ₗᵢ[ℝ] E3} {n x : E3} {u : Plane → ℝ} {a : Plane}
local notation "Q" => i.toContinuousLinearMap.adjoint
local notation "φ" => (fun y : Plane => i y + u y • n)
local notation "D" => (fun z : E3 => ⟪n, z⟫ - u (Q z))
local notation "H" => (fun y => fderiv ℝ (fderiv ℝ u) y)

private theorem projected_sum (L : E3 →L[ℝ] ℝ) (M : Plane →L[ℝ] ℝ) :
    ∑ k, L (b₃ k) * M (Q (b₃ k)) = ∑ j, L (i (b₂ j)) * M (b₂ j) := by
  let v := (toDual ℝ E3).symm L
  let w := (toDual ℝ Plane).symm M
  have he (z : E3) : M (Q z) = ⟪z, i w⟫ := by
    rw [real_inner_comm, ← show i.toContinuousLinearMap w = i w from rfl,
      ← adjoint_inner_right]
    exact toDual_symm_apply.symm
  have hf (z : Plane) : L (i z) = ⟪Q v, z⟫ := by
    rw [adjoint_inner_left]
    exact toDual_symm_apply.symm
  have hv (z : E3) : L z = ⟪v, z⟫ := toDual_symm_apply.symm
  have hw (z : Plane) : M z = ⟪z, w⟫ := by rw [real_inner_comm]; exact toDual_symm_apply.symm
  simp_rw [he, hf, hv, hw]
  rw [(b₃).sum_inner_mul_inner, (b₂).sum_inner_mul_inner, adjoint_inner_left]
  rfl

private theorem projected_pair (P : E3 →L[ℝ] E3 →L[ℝ] ℝ)
    (M : Plane →L[ℝ] Plane →L[ℝ] ℝ) :
    ∑ k, ∑ l, P (b₃ k) (b₃ l) * M (Q (b₃ l)) (Q (b₃ k)) =
      ∑ j, ∑ k, P (i (b₂ k)) (i (b₂ j)) * M (b₂ j) (b₂ k) := by
  calc
    _ = ∑ k, ∑ j, P (b₃ k) (i (b₂ j)) * M (b₂ j) (Q (b₃ k)) := by
      exact Finset.sum_congr rfl fun k _ =>
        projected_sum (i := i) (P (b₃ k)) (M.flip (Q (b₃ k)))
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        projected_sum (i := i) (P.flip (i (b₂ j))) (M (b₂ j))

private theorem white_level_jet (hu : ContDiffAt ℝ 2 u (Q x)) :
    ContDiffAt ℝ 2 D x ∧ gradient D x = n - i (gradient u (Q x)) ∧
    ∀ v w, fderiv ℝ (fderiv ℝ D) x v w = -H (Q x) (Q v) (Q w) := by
  let L := innerSL ℝ n
  let P := Q
  have he : fderiv ℝ D =ᶠ[𝓝 x] fun y => L - (fderiv ℝ u (P y)).comp P := by
    filter_upwards [P.continuous.continuousAt.eventually (hu.eventually (by norm_num))]
      with y hy
    exact (L.hasFDerivAt.sub ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      P.hasFDerivAt)).fderiv
  refine ⟨L.contDiff.contDiffAt.sub (hu.comp (f := P) x P.contDiff.contDiffAt), ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, he.eq_of_nhds, sub_apply, comp_apply, inner_sub_left]
    have h : ⟪i (gradient u (P x)), v⟫ = fderiv ℝ u (P x) (P v) := by
      rw [← inner_gradient_left, show P v = Q v from rfl, adjoint_inner_right]
      rfl
    exact (congrArg (fun t => ⟪n, v⟫ - t) h.symm)
  · intro v w
    have hd := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp x P.hasFDerivAt
    have hh := (hasFDerivAt_const L x).sub (hd.clm_comp (hasFDerivAt_const P x))
    rw [he.fderiv_eq]
    erw [hh.fderiv]
    simp only [zero_apply, zero_sub, neg_apply, add_apply, comp_apply, map_zero,
      zero_add, flip_apply, compL_apply]
    rfl

/-- Nondivergence equation for a graph in an arbitrary orthonormal
frame. The coefficients are evaluated at its unnormalized area vector.
This uses the mixed trace at fixed fiber argument. -/
theorem white_planar_equation_iff {G : E3 → E3 → ℝ}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a)
    (hh : ∀ᶠ y in 𝓝 (φ a), ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (φ a, z)) :
    graphEquationAt G D n (φ a) ↔
    let N := n - i (gradient u a)
    let P := fderiv ℝ (fderiv ℝ (G (φ a))) N
    (∑ j, ∑ k, P (i (b₂ j)) (i (b₂ k)) * H a (b₂ j) (b₂ k)) =
      mixedNormalTrace G (φ a) N := by
  let N := n - i (gradient u a)
  let P := fderiv ℝ (fderiv ℝ (G (φ a))) N
  have hax (y : Plane) : ⟪n, i y⟫ = 0 := (hi _).mpr ⟨y, rfl⟩
  have hdot : ⟪n, φ a⟫ = u a := by
    simp only [inner_add_right, hax, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, zero_add]
  have hq : Q (φ a) = a := by
    apply i.injective
    rw [white_projection_split hn hi, hdot, add_sub_cancel_right]
  have hzero : D (φ a) = 0 := by
    change ⟪n, φ a⟫ - u (Q (φ a)) = 0
    rw [hq, hdot, sub_self]
  have hne : N ≠ 0 := by
    intro hz
    have heq : n = i (gradient u a) := sub_eq_zero.mp hz
    have h := hax (gradient u a)
    rw [← heq, real_inner_self_eq_norm_sq, hn, one_pow] at h
    exact one_ne_zero h
  have hc : ContDiffAt ℝ 2 u (Q (φ a)) := by rwa [hq]
  obtain ⟨hd, hd', hess⟩ := white_level_jet (n := n) hc
  rw [hq] at hd' hess
  have hG : ContDiffAt ℝ 2 (Function.uncurry G) (φ a, gradient D (φ a)) := by
    rw [hd']
    exact hg N hne
  rw [graphEquationAt, graphFlux_div hh hG hd hzero, sub_eq_self,
    cahnHoffman_gradient_div hG hd, hd']
  have hcontr : ambientPair P (fderiv ℝ (fderiv ℝ D) (φ a)) =
      -∑ j, ∑ k, P (i (b₂ k)) (i (b₂ j)) * H a (b₂ j) (b₂ k) := by
    unfold ambientPair
    simp only [hess, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (projected_pair (i := i) P (H a))
  have hs : IsSymmSndFDerivAt ℝ (G (φ a)) N := by
    have hdG : ContDiffAt ℝ 2 (G (φ a)) N :=
      (hg _ hne).comp (f := fun z => (φ a, z)) N (contDiffAt_const.prodMk contDiffAt_id)
    exact hdG.isSymmSndFDerivAt (by norm_num)
  change mixedNormalTrace G (φ a) N + ambientPair P (fderiv ℝ (fderiv ℝ D) (φ a)) = 0 ↔
    (∑ j, ∑ k, P (i (b₂ j)) (i (b₂ k)) * H a (b₂ j) (b₂ k)) =
      mixedNormalTrace G (φ a) N
  rw [hcontr, ← sub_eq_add_neg, sub_eq_zero, eq_comm]
  have hsym : (∑ j, ∑ k, P (i (b₂ k)) (i (b₂ j)) * H a (b₂ j) (b₂ k)) =
      ∑ j, ∑ k, P (i (b₂ j)) (i (b₂ k)) * H a (b₂ j) (b₂ k) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      congrArg (fun t => t * H a (b₂ j) (b₂ k)) (hs _ _)
  rw [hsym]

theorem white_planar_equation {G : E3 → E3 → ℝ}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a)
    (hh : ∀ᶠ y in 𝓝 (φ a), ∀ (z : E3) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (φ a, z))
    (he : graphEquationAt G D n (φ a)) :
    let N := n - i (gradient u a)
    let P := fderiv ℝ (fderiv ℝ (G (φ a))) N
    (∑ j, ∑ k, P (i (b₂ j)) (i (b₂ k)) * H a (b₂ j) (b₂ k)) =
      mixedNormalTrace G (φ a) N := by
  exact (white_planar_equation_iff hn hi hu hh hg).mp he

end RemovableSingularityLean.RemovalCriteria
