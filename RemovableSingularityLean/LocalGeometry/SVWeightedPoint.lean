/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVWeightedProduct
public import RemovableSingularityLean.LocalGeometry.SVCof
import RemovableSingularityLean.LocalGeometry.SVExtendDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Pointwise localization of the Jacobi identity

§2. The normal speed only has to be C¹ on the patch.
A local smooth cutoff permits reuse of the unweighted flux
identity, and the product rule supplies the localization term.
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
local notation "Y₀" => joDual X
local notation "ρ" => joArea X

variable {w : Plane → ℝ} {Y : E3 → E3}

private theorem sv_local_speed (hu : ContDiffAt ℝ 1 u x) :
    ∃ v, ContDiff ℝ 1 v ∧ v =ᶠ[𝓝 x] u := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    (show {y | ContDiffAt ℝ 1 u y} ∈ 𝓝 x from hu.eventually (by simp))
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun y => χ y * u y, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · by_cases hy : y ∈ tsupport χ
    · rw [χ.tsupport_eq] at hy
      exact χ.contDiffAt.mul (h hy)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport χ) |>.eventually_mem hy]
        with z hz
      simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp only [hy, Pi.one_apply, one_mul]

theorem sv_weighted_point {A : E3 →L[ℝ] E3} {f : Fin 2 → E3}
    (hc : ContDiffAt ℝ 2 X x) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (D X y))
    (hN : ContDiffAt ℝ 1 N x) (hn : ‖N x‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, ⟪N y, D X y (b i)⟫ = 0)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (X x,N x))
    (hh : ∀ᶠ y in 𝓝 (X x), ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hT : ∀ i, A (D X x (b i)) = D N x (b i))
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hz : A (N x) = 0)
    (hf : Orthonormal ℝ f) (htf : ∀ i, ⟪N x, f i⟫ = 0)
    (hS : joCurvature F (X x,N x) f (fun i => A (f i)) = 0)
    (hu : ContDiffAt ℝ 1 u x) (hw : ContDiffAt ℝ 1 w x) (hY : ContDiff ℝ 1 Y)
    (he : ∀ᶠ y in 𝓝 x, Y (X y) = u y • N y) :
    (∑ j, D (svWeight X (w * (u * u)) (svC F ∘ Z) j) x (b j)) +
      svNewton X N (w * (u * u)) (svB F ∘ Z) x =
      w x * (ρ x * (joP F (Z x) (svGrad X u x) (svGrad X u x) -
        joQ F (Z x) f (fun i => A (f i)) * u x ^ 2) -
        ρ x * secondVariationDensity F Y (X x) (N x)) +
      ρ x * u x ^ 2 * svCorrection F (Z x) A f (svGrad X w x) := by
  obtain ⟨v, hv, h⟩ := sv_local_speed hu
  have he' : ∀ᶠ y in 𝓝 x, Y (X y) = v y • N y := by
    filter_upwards [he, h] with y hy hy' using hy.trans (by rw [hy'])
  have hG j : svWeight X (u * u) (svC F ∘ Z) j =ᶠ[𝓝 x]
      svWeight X (v * v) (svC F ∘ Z) j := by
    filter_upwards [h] with y hy
    simp only [svWeight, Pi.mul_apply, hy]
  have hV j i : svNewtonTest X (u * u) (svB F ∘ Z) j i =ᶠ[𝓝 x]
      svNewtonTest X (v * v) (svB F ∘ Z) j i := by
    filter_upwards [h] with y hy
    simp only [svNewtonTest, svWeight, Pi.mul_apply, hy]
  have hM : svNewton X N (u * u) (svB F ∘ Z) x = svNewton X N (v * v) (svB F ∘ Z) x := by
    simp only [svNewton, fun j i => (hV j i).fderiv_eq (𝕜 := ℝ)]
  obtain ⟨hg', hd⟩ := sv_extend_deriv hc hi.self_of_nhds hN hn ht.self_of_nhds hT hv hY he'
  have h₂ := sv_second_variation hg hh.self_of_nhds hn hf htf hA hz hg' he'.self_of_nhds hd
  rw [sv_weighted_product (u := u * u) hc hi hN hn ht hg hT hA hz hf htf hw (hu.mul hu), hM, h₂]
  simp only [fun j => (hG j).fderiv_eq (𝕜 := ℝ)]
  rw [sv_flux hc hi hN hn ht hg hh hT hA hz hf htf hS hv]
  have heq : svGrad X v x = svGrad X u x := by
    simp only [svGrad, h.fderiv_eq (𝕜 := ℝ)]
  simp only [heq, h.self_of_nhds, Pi.mul_apply, svB, svC, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  ring

end RemovableSingularityLean.LocalGeometry
