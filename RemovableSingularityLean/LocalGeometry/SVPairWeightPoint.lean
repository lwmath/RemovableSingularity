/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVPairPoint
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Pointwise localization of the classical pairing

§2. Differentiate the product of a scalar weight
and the classical flux. A cutoff in a neighborhood of the
point preserves the tangential gradient and its derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {F : E3 → E3 → ℝ} {X N : Plane → E3} {x : Plane} {u : Plane → ℝ}
local notation "Z" => (fun y => (X y, N y))
local notation "ρ" => joArea X
local notation "G" => (fun v => svWeight X v (svPairFlux F X N v))

private theorem sv_pair_local (hu : ContDiffAt ℝ 2 u x) :
    ∃ v, ContDiff ℝ 2 v ∧ v =ᶠ[𝓝 x] u ∧ svGrad X v =ᶠ[𝓝 x] svGrad X u ∧
      ∀ j, G v j =ᶠ[𝓝 x] G u j := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    (show {y | ContDiffAt ℝ 2 u y} ∈ 𝓝 x from hu.eventually (by simp))
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let v := fun y => χ y * u y
  have he : v =ᶠ[𝓝 x] u := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    simp only [v, hy, Pi.one_apply, one_mul]
  have hg : svGrad X v =ᶠ[𝓝 x] svGrad X u := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    simp only [svGrad, hy]
  refine ⟨v, contDiff_iff_contDiffAt.mpr fun y => ?_, he, hg, ?_⟩
  · by_cases hy : y ∈ tsupport χ
    · rw [χ.tsupport_eq] at hy
      exact χ.contDiffAt.mul (h hy)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport χ) |>.eventually_mem hy]
        with z hz
      simp only [v, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · intro j
    filter_upwards [he, hg] with y hy hy'
    simp only [svWeight, svPairFlux, hy, hy']

theorem sv_pair_weight_smooth (hc : ContDiffAt ℝ 2 X x) (hi : Function.Injective (D X x))
    (hN : ContDiffAt ℝ 1 N x) (ht : ∀ i, ⟪N x, D X x (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x)) (hu : ContDiffAt ℝ 2 u x)
    (j : Fin 2) : ContDiffAt ℝ 1 (G u j) x := by
  obtain ⟨v, hv, -, -, he⟩ := sv_pair_local (F := F) (X := X) (N := N) hu
  have h := sv_weight_smooth hc hi ht (hv.contDiffAt.of_le (by decide))
    (sv_pair_flux_smooth hc hi hN ht hg hv) j
  exact h.congr_of_eventuallyEq (he j).symm

theorem sv_pair_weight_point {A : E3 →L[ℝ] E3} {f : Fin 2 → E3} {w : Plane → ℝ}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ (z : E3) (t : ℝ), F (X x) (t • z) = |t| * F (X x) z)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 1 w x) :
    (∑ j, D (w * G u j) x (b j)) =
      w x * (ρ x * (joP F (Z x) (svGrad X u x) (svGrad X u x) -
        joQ F (Z x) f (fun i => A (f i)) * u x ^ 2) +
        ρ x * u x * joJacobi F (Z x) f (fun i => A (f i)) (u x) (svGrad X u x)
          (fun i => svHess X N u x (f i))) +
      ρ x * u x * joP F (Z x) (svGrad X u x) (svGrad X w x) := by
  obtain ⟨v, hv, he, hgrad, he'⟩ := sv_pair_local (F := F) (X := X) (N := N) hu
  have h := sv_pair_point hc hi hN hn ht hg hh hT hf htf hv
  have hess (i) : svHess X N v x (f i) = svHess X N u x (f i) := by
    simp only [svHess, hgrad.fderiv_eq (𝕜 := ℝ)]
  simp only [fun j => (he' j).fderiv_eq (𝕜 := ℝ), he.self_of_nhds, hgrad.self_of_nhds,
    hess] at h
  have hd (j) : D (w * G u j) x (b j) =
      w x * D (G u j) x (b j) + G u j x * D w x (b j) := by
    have hg' := sv_pair_weight_smooth hc hi.self_of_nhds hN ht.self_of_nhds hg hu j
    rw [((hw.differentiableAt one_ne_zero).hasFDerivAt.mul
      (hg'.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    simp
  simp only [hd, Finset.sum_add_distrib, ← Finset.mul_sum, h, sub_neg_eq_add]
  rw [add_comm (ρ x * u x * _)]
  congr 1
  simp only [svGrad, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, svWeight, svPairFlux]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end RemovableSingularityLean.LocalGeometry
