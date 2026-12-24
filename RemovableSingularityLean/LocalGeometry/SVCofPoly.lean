/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVCofFrame
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The exact normal-area polynomial

§2. Use the affine deformation of the identity with the
prescribed velocity jet. Its second-order coefficient involves the
tangential Newton transformation and requires no normal derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "End₃" => E3 →L[ℝ] E3
local notation "I₃" => ContinuousLinearMap.id ℝ E3
variable {n g : E3} {e : Fin 2 → E3} {T : E3 →L[ℝ] E3} {u : ℝ}

private theorem sv_det_eventually (L : End₃) :
    ∀ᶠ t : ℝ in 𝓝 0, (spatialMatrix (I₃ + t • L)).det ≠ 0 := by
  have hm (i j : Fin 3) : Continuous (fun A : End₃ => spatialMatrix A i j) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  have hc : Continuous (fun A : End₃ => (spatialMatrix A).det) := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have ht := hc.comp (f := fun t : ℝ => I₃ + t • L)
    (continuous_const.add (continuous_id.smul continuous_const))
  exact ht.continuousAt.eventually_ne (by
    change (spatialMatrix (I₃ + (0 : ℝ) • L)).det ≠ 0
    have he : I₃ + (0 : ℝ) • L = I₃ := by
      ext1 v
      rw [add_apply, smul_apply, zero_smul, add_zero]
    rw [he, spatialMatrix_id, Matrix.det_one]
    exact one_ne_zero)

private theorem sv_cofactor_algebra (v w n : E3) (a b c p q t u : ℝ) :
    (t * (u * b) * (t * q) - (1 + t * (u * c)) * (t * p)) • v +
    (-((1 + t * (u * a)) * (t * q)) + t * (u * b) * (t * p)) • w +
    ((1 + t * (u * a)) * (1 + t * (u * c)) - t * (u * b) * (t * (u * b))) • n =
    n + t • ((u * (a + c)) • n - (p • v + q • w)) +
    (t ^ 2 / 2) •
      ((u ^ 2 * ((a + c) ^ 2 - (a ^ 2 + b ^ 2 + (b ^ 2 + c ^ 2)))) • n -
       (2 * u) • ((a + c) • (p • v + q • w) -
        (p • (a • v + b • w) + q • (b • v + c • w)))) := by
  module

private theorem sv_tangent_norm
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    {v : E3} (hv : ⟪n, v⟫ = 0) : ‖v‖ ^ 2 = ⟪e 0, v⟫ ^ 2 + ⟪e 1, v⟫ ^ 2 := by
  have h := congrArg (fun w => ⟪w, v⟫) (jo_tangent_expansion hn he ht hv)
  simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm _ v, sq] at h
  simpa only [sq] using h.symm

theorem sv_cofactor_polynomial {L : End₃}
    (hn : ‖n‖ = 1) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hs : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫) (hz : T n = 0) (hg : ⟪n, g⟫ = 0)
    (hd : ∀ v, ⟪n, v⟫ = 0 → L v = u • T v + ⟪g, v⟫ • n) :
    let H := ∑ i, ⟪e i, T (e i)⟫
    let K := H ^ 2 - ∑ i, ‖T (e i)‖ ^ 2
    ∀ᶠ t : ℝ in 𝓝 0, cofactorNormal (I₃ + t • L) n =
      n + t • ((u * H) • n - g) +
        (t ^ 2 / 2) • ((u ^ 2 * K) • n - (2 * u) • (H • g - T g)) := by
  intro H K
  have ha (v : E3) : ⟪n, T v⟫ = 0 := by rw [← hs, hz, inner_zero_left]
  have hb : ⟪e 1, T (e 0)⟫ = ⟪e 0, T (e 1)⟫ := by rw [← hs, real_inner_comm]
  have hv (i) := jo_tangent_expansion hn he ht (ha (e i))
  have hg' := jo_tangent_expansion hn he ht hg
  have hTg := congrArg T hg'
  simp only [Fin.sum_univ_two, map_add, map_smul] at hg' hTg hv
  have hv₀ := hv 0
  have hv₁ := hv 1
  simp only [real_inner_comm _ (T _), hb] at hv₀ hv₁
  have hk (i) := sv_tangent_norm hn he ht (ha (e i))
  have hen (i) : ⟪e i, n⟫ = 0 := (real_inner_comm n _).trans (ht i)
  filter_upwards [sv_det_eventually L] with t ht'
  rw [sv_cofactor_frame hn he ht ht']
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, hd _ (ht _), inner_add_right, real_inner_smul_right,
    ht, hen, ha, real_inner_self_eq_norm_sq, hn, orthonormal_iff_ite.mp he,
    one_pow, mul_one, mul_zero, zero_add, add_zero, hb, H, K, Fin.sum_univ_two,
    hk, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have h := sv_cofactor_algebra (e 0) (e 1) n ⟪e 0, T (e 0)⟫ ⟪e 0, T (e 1)⟫
    ⟪e 1, T (e 1)⟫ ⟪g, e 0⟫ ⟪g, e 1⟫ t u
  rw [hv₀, hv₁, hg', hTg] at h
  exact h

end RemovableSingularityLean.LocalGeometry
