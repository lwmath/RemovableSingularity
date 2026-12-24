/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.LocalGeometry.JOTangent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An orthonormal frame parallel at the center

§4. Reflect each initial tangent vector in the plane
orthogonal to the sum of the two normals. The resulting frame has
zero tangential derivative at the center of the normal chart.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry FiniteGenus
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "D" => fderiv ℝ

variable {S : Set E3} {x n : E3} {φ ν : Plane → E3} {e : Fin 2 → E3}

/-- Local orthonormal frame in the complement of the moving normal. -/
@[expose] noncomputable def higherMovingFrame (n : E3) (e : Fin 2 → E3)
    (ν : Plane → E3) (y : Plane) (i : Fin 2) : E3 :=
  e i - (⟪ν y,e i⟫ / (1 + ⟪ν y,n⟫)) • (ν y + n)

theorem higherMovingFrame_center (ht : ∀ i, ⟪n,e i⟫ = 0) (hν : ν 0 = n) :
    higherMovingFrame n e ν 0 = e := by
  funext i
  simp [higherMovingFrame, hν, ht]

/-- Reflection preserves orthonormality and lands in the new tangent plane. -/
theorem higherMovingFrame_near (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hν : ν 0 = n) (hc : ContinuousAt ν 0)
    (hu : ∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) :
    ∀ᶠ y in 𝓝 0, Orthonormal ℝ (higherMovingFrame n e ν y) ∧
      ∀ i, ⟪ν y,higherMovingFrame n e ν y i⟫ = 0 := by
  have hd : ContinuousAt (fun y => 1 + ⟪ν y,n⟫) 0 :=
    continuousAt_const.add (hc.inner continuousAt_const)
  have h0 : 1 + ⟪ν 0,n⟫ ≠ 0 := by simp [hν,hn]
  filter_upwards [hu, hd.eventually_ne h0] with y hy hne
  let m := ν y
  have hl : ⟪m+n,m+n⟫ = 2 * (1 + ⟪m,n⟫) := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm n m,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, show ‖m‖ = 1 from hy]
    ring
  have hz (i) : ⟪m+n,e i⟫ = ⟪m,e i⟫ := by rw [inner_add_left, ht, add_zero]
  have hq : 1 + ⟪m,n⟫ ≠ 0 := hne
  let t (i) := ⟪m,e i⟫ / (1 + ⟪m,n⟫)
  constructor
  · refine orthonormal_iff_ite.mpr fun i j => ?_
    change ⟪e i - t i • (m+n),e j - t j • (m+n)⟫ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (m+n) (e i), hz, hz, hl, ← orthonormal_iff_ite.mp he]
    unfold t
    field_simp
    ring
  · intro i
    change ⟪m,e i - t i • (m+n)⟫ = 0
    unfold t
    rw [inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
      show ‖m‖ = 1 from hy, one_pow, div_mul_cancel₀ _ hq, sub_self]

/-- Each reflected vector is in the image of the chart differential nearby. -/
theorem higherMovingFrame_tangent (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hc : ContinuousAt ν 0) (hu : ∀ᶠ y in 𝓝 0, ‖ν y‖ = 1)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y,D φ y v⟫ = 0) (b : Frame) :
    let E := higherMovingFrame n (D φ 0 ∘ b) ν
    ∀ᶠ y in 𝓝 0, φ y ∈ S ∧ Orthonormal ℝ (E y) ∧ ∀ i, ∃ v, D φ y v = E y i := by
  intro E
  obtain ⟨he,hperp⟩ := higher_tangent_frame h b
  obtain ⟨Q,hQ,_⟩ := h.2.2.2.2.1
  filter_upwards [h.2.2.2.1, h.2.2.1.eventually (by simp), hQ.eventually_nhds, hu, ht,
    higherMovingFrame_near h.1 he hperp hν hc hu] with y hy hφ hQ' hyu hyt hE
  have hd := Q.hasFDerivAt.comp y ((hφ.differentiableAt (by decide)).hasFDerivAt.sub_const x)
  have hi : Function.LeftInverse Q (D φ y) := fun v =>
    DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hQ')) v
  exact ⟨hy,hE.1,fun i => (jo_patch_range hyu hi.injective hyt _).mp (hE.2 i)⟩

/-- The derivative is purely normal at the origin, for every tangent direction. -/
theorem higherMovingFrame_deriv (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n,e i⟫ = 0)
    (hν : ν 0 = n) (hc : ContDiffAt ℝ 1 ν 0) :
    ContDiffAt ℝ 1 (higherMovingFrame n e ν) 0 ∧
      ∀ v i, D (higherMovingFrame n e ν) 0 v i = -⟪D ν 0 v,e i⟫ • n := by
  let q := fun y => (1 + ⟪ν y,n⟫)⁻¹
  have hq : ContDiffAt ℝ 1 q 0 :=
    (contDiffAt_const.add (hc.inner ℝ contDiffAt_const)).inv (by simp [hν,hn])
  have hi (i) : ContDiffAt ℝ 1 (fun y => ⟪ν y,e i⟫) 0 := hc.inner ℝ contDiffAt_const
  have hE : ContDiffAt ℝ 1 (higherMovingFrame n e ν) 0 := by
    refine contDiffAt_pi.mpr fun i => ?_
    simp only [higherMovingFrame, div_eq_mul_inv]
    exact contDiffAt_const.sub (((hi i).mul hq).smul (hc.add contDiffAt_const))
  refine ⟨hE, ?_⟩
  intro v i
  have hd := hc.differentiableAt one_ne_zero
  have h0 := (hd.hasFDerivAt.inner ℝ (hasFDerivAt_const (e i) 0)).mul
    (hq.differentiableAt one_ne_zero).hasFDerivAt
  have h := (h0.smul (hd.hasFDerivAt.add_const n)).const_sub (e i)
  have he : D (fun y => higherMovingFrame n e ν y i) 0 v = -⟪D ν 0 v,e i⟫ • n := by
    simp only [higherMovingFrame, div_eq_mul_inv]
    rw [show D (fun y => e i - (⟪ν y,e i⟫ * q y) • (ν y + n)) 0 = _ from h.fderiv]
    simp [q, hν, hn, ht, ← two_smul ℝ n, smul_smul]
    ring_nf
  rw [fderiv_apply (hE.differentiableAt one_ne_zero)] at he
  exact he

/-- Operator norm control for the derivative of any actual local unit normal. -/
theorem higher_normal_deriv_le (hs : embedded_surface S) (h : normal_chart S x n φ)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (hu : ∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y,D φ y v⟫ = 0)
    (v : Plane) : ‖D ν 0 v‖ ≤ gapBaseCurvature S x * ‖v‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsum : ∑ i, ‖D ν 0 (b i)‖ ^ 2 = gapBaseCurvature S x ^ 2 := by
    rw [h.gapBaseCurvature_sq hs hu.self_of_nhds hd ht b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp := jo_normal_tangent hd hu (b i)
    rw [hν] at hp
    obtain ⟨j,hj,hplane⟩ := h.2.2.2.2.2.1
    obtain ⟨w,hw⟩ := (hplane _).mp hp
    simp only [normalMatrix, Matrix.of_apply, ← hw, hj, j.inner_map_map, j.norm_map,
      b.sum_sq_inner_left]
  calc
    ‖D ν 0 v‖ = ‖∑ j, (b.repr v j) • D ν 0 (b j)‖ := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
    _ ≤ ∑ j, ‖D ν 0 (b j)‖ * |⟪b j,v⟫| := by
      simpa only [norm_smul, Real.norm_eq_abs, b.repr_apply_apply, mul_comm] using
        norm_sum_le Finset.univ (fun j => (b.repr v j) • D ν 0 (b j))
    _ ≤ _ := by
      have hk : 0 ≤ gapBaseCurvature S x := Real.sqrt_nonneg _
      simpa only [sq_abs, b.sum_sq_inner_right, hsum, Real.sqrt_sq hk,
        Real.sqrt_sq (norm_nonneg v)] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun j => ‖D ν 0 (b j)‖) (fun j => |⟪b j,v⟫|)

end RemovableSingularityLean.OneSidedCurvature
