/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnDisk
import RemovableSingularityLean.OneSidedCurvature.TubeLocalShape
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing terminal normals by the slope on the disk

§7. In a tangent graph a nearby normal of the same
orientation differs from the central normal by at most twice the
slope. Estimate that slope by the central Hessian and its modulus
on the segment to the projected point.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "R" => (1/256 : ℝ)

variable {S : Set E3} {p q n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {a : Plane} {t d : ℝ}

private theorem full_turn_graph_tangent
    (hn : euclideanUnitNormal S (p + t • (i a + v a • n)) q)
    (ht : 0 < t) (hv : ContDiffAt ℝ 2 v a)
    (hX : ∀ᶠ z in 𝓝 a, p + t • (i z + v z • n) ∈ S) (u : Plane) :
    ⟪q,i u⟫ + D v a u * ⟪q,n⟫ = 0 := by
  let X := fun z => p + t • (i z + v z • n)
  obtain ⟨_,f,hf,ho⟩ := hn
  have hd := ((i.toContinuousLinearMap.hasFDerivAt.add
    ((hv.differentiableAt (by decide)).hasFDerivAt.smul_const n)).const_smul t).const_add p
  have he : f ∘ X =ᶠ[𝓝 a] fun _ => 0 :=
    (hX.and (hd.continuousAt.eventually hf.2.2)).mono fun _ h => h.2.mp h.1
  have hc : ContDiffAt ℝ 1 f (X a) := hf.1.contDiffAt
  have h := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp a hd
  have hz := ho _ (DFunLike.congr_fun (h.unique
    ((hasFDerivAt_const (0:ℝ) a).congr_of_eventuallyEq he)) u)
  change ⟪q,t • (i u + D v a u • n)⟫ = 0 at hz
  rw [real_inner_smul_right,inner_add_right,real_inner_smul_right] at hz
  exact (mul_eq_zero.mp hz).resolve_left ht.ne'

private theorem full_turn_normal_slope {m e : E3} {A : Plane →L[ℝ] ℝ}
    (hm : ‖m‖ = 1) (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hclose : ‖e-m‖ ≤ 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 → ∃ z, i z = w)
    (hA : ∀ u, ⟪m,i u⟫ + A u * ⟪m,n⟫ = 0) : ‖e-m‖ ≤ 2 * ‖A‖ := by
  let w := m - ⟪m,e⟫ • e
  have hw : ⟪e,w⟫ = 0 := by
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one,
      real_inner_comm m e,sub_self]
  have hw' : ⟪m,w⟫ = ‖w‖^2 := by
    have h := real_inner_self_eq_norm_sq w
    conv_lhs at h => lhs; unfold w
    rwa [inner_sub_left,real_inner_smul_left,hw,mul_zero,sub_zero] at h
  obtain ⟨u,hu⟩ := hi w hw
  have huv : ‖u‖ = ‖w‖ := by rw [← hu,i.norm_map]
  have hb : ‖w‖ ≤ ‖A‖ := by
    have h := hA u
    rw [hu,hw',← eq_neg_iff_add_eq_zero] at h
    have h₁ : ‖w‖^2 ≤ ‖A‖ * ‖w‖ := by
      conv_lhs => rw [← abs_of_nonneg (sq_nonneg ‖w‖),h,abs_neg,abs_mul]
      have h₂ := abs_real_inner_le_norm m n
      rw [hm,hn,mul_one] at h₂
      refine (mul_le_of_le_one_right (abs_nonneg _) h₂).trans ?_
      rw [← huv]
      exact A.le_opNorm _
    by_cases hw₀ : ‖w‖ = 0
    · rw [hw₀]; exact norm_nonneg _
    rw [sq] at h₁
    exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw₀))).mp h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb zero_le_two)
  have heq : ‖w‖^2 = 1 - ⟪m,e⟫^2 := by
    rw [← hw']
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hm,one_pow,sq]
  have hc := pow_le_pow_left₀ (norm_nonneg _) hclose 2
  rw [norm_sub_sq_real,he,hm,real_inner_comm m e] at hc
  have hle : ⟪m,e⟫ ≤ 1 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm m e).trans (by rw [hm,he,mul_one]))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,he,hm,real_inner_comm m e,mul_pow,heq]
  linarith only [mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ 1 + 2 * ⟪m,e⟫ by linarith only [hc])]

theorem full_turn_graph_slope {N : E3 → E3} (hs : embedded_surface S)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hp : p ∈ S) (ht : 0 < t) (he : n = gapBaseNormal S p p) (hn' : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) (hv : ContDiffAt ℝ 2 v a)
    (hX : ∀ᶠ z in 𝓝 a, p + t • (i z + v z • n) ∈ S)
    (hq : p + t • (i a + v a • n) = q) (hclose : ‖N p-N q‖ ≤ 1) :
    ‖N p-N q‖ ≤ 2 * ‖D v a‖ := by
  obtain ⟨g,hg,hmatch⟩ := IntrinsicFlux.flux_normal_chart hs hp (hc _ hp)
    (eventually_mem_nhdsWithin.mono hn)
  have hspan (w) (h : ⟪N p,w⟫ = 0) : ∃ z, i z = w := by
    apply (hi w).mp
    rw [he]
    rw [hmatch.self_of_nhdsWithin hp] at h
    rcases tube_local_shape hs hp hg with ⟨h₁,_⟩ | ⟨h₁,_⟩
    · rwa [h₁]
    rw [h₁,inner_neg_left,h,neg_zero]
  subst q
  exact full_turn_normal_slope (hn _ hX.self_of_nhds).1 (hn _ hp).1 hn' hclose hspan
    (full_turn_graph_tangent (hn _ hX.self_of_nhds) ht hv hX)

theorem full_turn_slope_bound {C B : ℝ} (hC : 0 ≤ C) (hB : ‖D (D v) 0‖ ≤ B)
    (h₀ : D v 0 = 0) (ha : a ∈ ball 0 (R/2))
    (hc : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 v y)
    (hH : ∀ y ∈ ball 0 (R/2), ‖D (D v) y - D (D v) 0‖ ≤ C * Real.sqrt ‖y‖) :
    ‖D v a‖ ≤ (B + C * Real.sqrt ‖a‖) * ‖a‖ := by
  have hs : closedBall 0 ‖a‖ ⊆ ball (0:Plane) (R/2) :=
    closedBall_subset_ball (mem_ball_zero_iff.mp ha)
  have hd (y) (hy : y ∈ closedBall 0 ‖a‖) : DifferentiableAt ℝ (D v) y :=
    ((hc y (ball_subset_ball (by norm_num : R/2 ≤ R) (hs hy))).fderiv_right
      (m := 1) (by decide)).differentiableAt one_ne_zero
  have hb (y) (hy : y ∈ closedBall 0 ‖a‖) : ‖D (D v) y‖ ≤ B + C * Real.sqrt ‖a‖ := by
    have h := (hH y (hs hy)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mem_closedBall_zero_iff.mp hy)) hC)
    linarith only [h,hB,(le_abs_self _).trans (abs_norm_sub_norm_le (D (D v) y) (D (D v) 0))]
  have hh := (convex_closedBall (0:Plane) ‖a‖).norm_image_sub_le_of_norm_fderiv_le hd hb
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr (le_refl _))
  rwa [h₀,sub_zero,sub_zero] at hh

end RemovableSingularityLean.StableRemoval
