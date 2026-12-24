/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SLDensity
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Equivalence of the two graph equations

§2. Differentiate the flux along the graph jet, including the
base and height terms. The chain rule first applies to any C² density.
For a density from a rescaled orthonormal chart the resulting equation
uses precisely the mixed trace and vertical Hessian of the integrand.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Metric InnerProductSpace RemovalCriteria ContinuousLinearMap
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Ω" => ball (0 : E3) 1

private theorem density_slope_expansion (A : Jet →L[ℝ] ℝ) (w : Plane) :
    A (0, 0, w) = ∑ j, A (0, 0, e j) * ⟪e j, w⟫ := by
  let V := (inr ℝ Plane (ℝ × Plane)).comp (inr ℝ ℝ Plane)
  change A (V w) = _
  conv => lhs; rw [← (e).sum_repr' w, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- At every C² jet the pointwise divergence equation is equivalent to
the contraction against the Hessian with the full lower-order term. -/
theorem graphbound_flux_equation {L : Jet → ℝ} {u : Plane → ℝ} {y : Plane}
    (hu : ContDiffAt ℝ 2 u y) (hL : ContDiffAt ℝ 2 L (y, u y, gradient u y)) :
    let J := fun z => (z, u z, gradient u z)
    let H := fderiv ℝ (fderiv ℝ L) (J y)
    (∑ k, fderiv ℝ (fun z => fderiv ℝ L (J z) (0, 0, e k)) y (e k)) =
      fderiv ℝ L (J y) (0, 1, 0) ↔
    (∑ a, ∑ b, H (0, 0, e a) (0, 0, e b) * fderiv ℝ (fderiv ℝ u) y (e a) (e b)) =
      fderiv ℝ L (J y) (0, 1, 0) - (∑ k, H (e k, 0, 0) (0, 0, e k)) -
        H (0, 1, 0) (0, 0, gradient u y) := by
  intro J H
  let G := (toDual ℝ Plane).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ u) y)
  have hg : HasFDerivAt (gradient u) G y :=
    (toDual ℝ Plane).symm.toContinuousLinearMap.hasFDerivAt.comp y
      ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hG (v w : Plane) : ⟪w, G v⟫ = fderiv ℝ (fderiv ℝ u) y v w := by
    rw [real_inner_comm]
    exact toDual_symm_apply
  have hj := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk
    ((hu.differentiableAt (by decide)).hasFDerivAt.prodMk hg)
  have hd := ((hL.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp y hj
  have hflux (v : Plane) :
      fderiv ℝ (fun z => fderiv ℝ L (J z) (0, 0, v)) y v =
        H (v, fderiv ℝ u y v, G v) (0, 0, v) := by
    have h := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((0, 0, v) : Jet) y)
    rw [show fderiv ℝ (fun z => fderiv ℝ L (J z) (0, 0, v)) y = _ from h.fderiv]
    simp only [add_apply, comp_apply, zero_apply, map_zero, zero_add, flip_apply]
    rfl
  have hsplit (v : Plane) :
      H (v, fderiv ℝ u y v, G v) (0, 0, v) =
        H (v, 0, 0) (0, 0, v) + H (0, 1, 0) (0, 0, v) * ⟪v, gradient u y⟫ +
        ∑ j, H (0, 0, v) (0, 0, e j) * fderiv ℝ (fderiv ℝ u) y v (e j) := by
    have hv : (v, fderiv ℝ u y v, G v) =
        (v, 0, 0) + fderiv ℝ u y v • ((0, 1, 0) : Jet) + (0, 0, G v) := by simp
    have hs : H (0, 0, G v) (0, 0, v) = H (0, 0, v) (0, 0, G v) :=
      hL.isSymmSndFDerivAt (by simp) _ _
    rw [hv, map_add, map_add, map_smul, add_apply, add_apply, smul_apply, smul_eq_mul,
      hs, density_slope_expansion (H (0, 0, v)) (G v), real_inner_comm (gradient u y),
      inner_gradient_left, mul_comm]
    simp only [hG]
  simp only [hflux, hsplit, Finset.sum_add_distrib]
  rw [density_slope_expansion (H (0, 1, 0)) (gradient u y)]
  constructor <;> intro h <;> linarith only [h]

/-- The divergence form of the graph equation is equivalent to the
nondivergence equation expressed in the ambient coefficients. -/
theorem graphbound_density_equation {F : E3 → E3 → ℝ}
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    {q n : E3} {t : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, i w⟫ = 0)
    {u : Plane → ℝ} {y : Plane} (hu : ContDiffAt ℝ 2 u y)
    (hp : q + t • (i y + u y • n) ∈ Ω) :
    let L := fun p : Jet => F (q + t • (i p.1 + p.2.1 • n)) (n - i p.2.2)
    let J := fun z => (z, u z, gradient u z)
    let x := q + t • (i y + u y • n)
    let N := n - i (gradient u y)
    let P := fderiv ℝ (fderiv ℝ (F x)) N
    (∑ k, fderiv ℝ (fun z => fderiv ℝ L (J z) (0, 0, e k)) y (e k)) =
      fderiv ℝ L (J y) (0, 1, 0) ↔
    (∑ a, ∑ b, P (i (e a)) (i (e b)) * fderiv ℝ (fderiv ℝ u) y (e a) (e b)) =
      t * mixedNormalTrace F x N := by
  intro L J x N P
  have hN : N ≠ 0 := by
    have hu : ⟪n, N⟫ = 1 := by
      unfold N
      rw [inner_sub_right, hi, real_inner_self_eq_norm_sq, hn, one_pow, sub_zero]
    intro hz
    rw [hz, inner_zero_right] at hu
    exact zero_ne_one hu
  have hc : ContDiffAt ℝ 2 (Function.uncurry F) (x, N) :=
    (hf x hp N hN).of_le (by decide)
  have hL : ContDiffAt ℝ 2 L (J y) := by
    let T := fun p : Jet => (q + t • (i p.1 + p.2.1 • n), n - i p.2.2)
    have hT : ContDiffAt ℝ 2 T (J y) := by
      have h : ContDiff ℝ 2 (i : Plane → E3) := i.toContinuousLinearMap.contDiff
      exact (contDiffAt_const.add (((h.contDiffAt.comp _ contDiffAt_fst).add
        (contDiffAt_snd.fst.smul contDiffAt_const)).const_smul t)).prodMk
        (contDiffAt_const.sub (h.contDiffAt.comp _ contDiffAt_snd.snd))
    exact hc.comp (f := T) (J y) hT
  obtain ⟨ha, hb⟩ := graphbound_density_coefficients hh hf hn hi (J y) hp
  refine (graphbound_flux_equation hu hL).trans ?_
  apply Iff.of_eq
  refine congrArg₂ Eq ?_ hb
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (fun c => c * fderiv ℝ (fderiv ℝ u) y (e a) (e b)) (ha a b)

end RemovableSingularityLean.LocalGeometry
