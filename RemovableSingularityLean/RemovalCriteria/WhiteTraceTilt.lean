/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.ProjectedField
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transversality in tangent graph coordinates

§3. At the center of the rescaled tangent graph, the horizontal
component of the cylinder axis is tangent to the surface. Its length
is therefore controlled by the tilt of the surface.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology FiniteGenus
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Either orientation of the graph normal makes a uniformly nonzero
angle with the horizontal plane of the cylinder. -/
theorem white_trace_tilt {S : Set E3} {p n m : E3} {r : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} (hs : embedded_surface S) (hp : p ∈ S) (hr : 0 < r)
    (hn : ‖n‖ = 1) (ht : ‖surfaceProjection hs p n‖ ≤ 1 / 2) (hm : ‖m‖ = 1)
    (hi : ∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, i z = w) (hv : v 0 = 0) (hd : fderiv ℝ v 0 = 0)
    (hc : ContDiffAt ℝ 2 v 0) (hg : ∀ᶠ y in 𝓝 (0 : Plane), p + r • (i y + v y • m) ∈ S) :
    1 / 2 ≤ |⟪m, n⟫| := by
  obtain ⟨f, hf⟩ := hs p hp
  let G := fun y => p + r • (i y + v y • m)
  have h0 : G 0 = p := by simp only [G, map_zero, hv, zero_smul, add_zero, smul_zero]
  have hG : HasFDerivAt G (r • i.toContinuousLinearMap) 0 := by
    have h := (hc.differentiableAt (by norm_num)).hasFDerivAt
    rw [hd] at h
    have h' := ((i.toContinuousLinearMap.hasFDerivAt.fun_add
      (h.smul_const m)).fun_const_smul r).const_add p
    rw [ContinuousLinearMap.zero_smulRight, add_zero] at h'
    exact h'
  have hcont : Tendsto G (𝓝 0) (𝓝 p) := h0 ▸ hG.continuousAt.tendsto
  have hz : f ∘ G =ᶠ[𝓝 0] fun _ => 0 :=
    (hg.and (hcont.eventually hf.2.2)).mono fun _ h => h.2.mp h.1
  have hdf : DifferentiableAt ℝ f (G 0) := by
    rw [h0]
    exact hf.1.contDiffAt.differentiableAt (by norm_num)
  have hder := hz.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hdf hG.differentiableAt, hG.fderiv, h0, fderiv_const_apply] at hder
  let w := n - ⟪m, n⟫ • m
  have hw : ⟪m, w⟫ = 0 := by
    rw [show w = n - ⟪m, n⟫ • m from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hm, one_pow, mul_one, sub_self]
  have htan : fderiv ℝ f p w = 0 := by
    obtain ⟨y, hy⟩ := (hi w).mp hw
    have h : fderiv ℝ f p (r • i y) = 0 := DFunLike.congr_fun hder y
    rw [hy, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hr.ne'
  have he : ⟪surfaceProjection hs p n, w⟫ = ‖w‖ ^ 2 := by
    rw [surfaceProjection_of_equation hs hp hf, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr htan]
    have h : ⟪n - ⟪m, n⟫ • m, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    rwa [inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero] at h
  have hbound : ‖w‖ ≤ 1 / 2 := by
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]
      norm_num
    have hle := real_inner_le_norm (surfaceProjection hs p n) w
    rw [he, sq] at hle
    exact (le_of_mul_le_mul_right hle h).trans ht
  have h := norm_le_norm_add_norm_sub' n (⟪m, n⟫ • m)
  rw [hn, norm_smul, Real.norm_eq_abs, hm, mul_one] at h
  linarith only [h, hbound]

end RemovableSingularityLean.RemovalCriteria
