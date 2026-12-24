/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Flattening a regular level set in a fixed metric

§2. On the sheet, orthogonal projection to the tangent
plane at the center distorts secants by arbitrarily little in a small
neighborhood. This holds after applying any fixed injective linear map.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace InnerProductSpace Manifold

/-- The projection to the plane normal to a unit vector. -/
@[expose] noncomputable def chartProject (n : E3) (hn : ‖n‖ = 1) (z : E3) : (ℝ ∙ n)ᗮ :=
  ⟨z - ⟪n, z⟫ • n, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, sub_self])⟩

private theorem chart_projection_scalar {n : E3} {D : E3 →L[ℝ] ℝ}
    (hn : ‖n‖ = 1) (hD : ∀ v, D v = 0 → ⟪n, v⟫ = 0) :
    D n ≠ 0 ∧ ∀ v, ⟪n, v⟫ = (D n)⁻¹ * D v := by
  have ha : D n ≠ 0 := by
    intro he
    have H := hD n he
    rw [real_inner_self_eq_norm_sq, hn, one_pow] at H
    exact one_ne_zero H
  refine ⟨ha, fun v => ?_⟩
  have h := hD (v - ((D n)⁻¹ * D v) • n) (by
    rw [map_sub, map_smul, smul_eq_mul, mul_comm, ← mul_assoc, mul_inv_cancel₀ ha,
      one_mul, sub_self])
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one] at h
  exact sub_eq_zero.mp h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem chart_distortion {a b : V} {K : ℝ} (hK : 1 < K)
    (h : K * ‖a - b‖ ≤ (K - 1) * ‖b‖) :
    ‖a‖ ≤ K * ‖b‖ ∧ ‖b‖ ≤ K * ‖a‖ := by
  have ha := abs_le.mp (abs_norm_sub_norm_le a b)
  constructor
  · linarith only [ha.2, h, le_mul_of_one_le_left (norm_nonneg (a - b)) hK.le]
  · linarith only [h, mul_le_mul_of_nonneg_left ha.1 (zero_le_one.trans hK.le)]

/-- Two-sided secant comparison on a C¹ surface in a fixed ambient norm. -/
theorem chart_flat_comparison {A : Set E3} {f : E3 → ℝ} {x n : E3}
    (hf : defines_surface_at 1 f A x) (hn : ‖n‖ = 1)
    (hD : ∀ v, fderiv ℝ f x v = 0 → ⟪n, v⟫ = 0)
    {L : E3 →L[ℝ] V} (hi : Function.Injective L) {K : ℝ} (hK : 1 < K) :
    ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ A ∩ U, ∀ z ∈ A ∩ U,
      dist (L (chartProject n hn y)) (L (chartProject n hn z)) ≤ K * dist (L y) (L z) ∧
      dist (L y) (L z) ≤ K * dist (L (chartProject n hn y)) (L (chartProject n hn z)) := by
  have hc : ContDiffAt ℝ 1 f x := by
    simpa only [Nat.cast_one] using contMDiffAt_iff_contDiffAt.mp hf.1
  obtain ⟨ha, hp⟩ := chart_projection_scalar hn hD
  let c := (fderiv ℝ f x n)⁻¹
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr (inv_ne_zero ha)
  have hln : 0 < ‖L n‖ := norm_pos_iff.mpr (fun h =>
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) (hi (h.trans (map_zero L).symm)))
  obtain ⟨C, hC, hlow⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have hC' : 0 < (C : ℝ) := hC
  have hk : 0 < K := zero_lt_one.trans hK
  let ε := (K - 1) / (K * (‖c‖ * ‖L n‖) * C)
  have hε : 0 < ε := div_pos (sub_pos.mpr hK) (by positivity)
  have he := (hc.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def hε
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_self_iff] at he
  obtain ⟨s, hs, hpair⟩ := he
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hs hf.2.2)
  refine ⟨U, ho, hx, ?_⟩
  intro y hy z hz
  have h₁ := hpair (mk_mem_prod (hU hy.2).1 (hU hz.2).1)
  change ‖f y - f z - fderiv ℝ f x (y - z)‖ ≤ ε * ‖y - z‖ at h₁
  rw [((hU hy.2).2).mp hy.1, ((hU hz.2).2).mp hz.1, sub_zero, zero_sub, norm_neg] at h₁
  have h₂ : dist y z ≤ C * dist (L y) (L z) := hlow.le_mul_dist y z
  rw [dist_eq_norm, dist_eq_norm] at h₂ ⊢
  apply chart_distortion hK
  have hdiff : L (chartProject n hn y) - L (chartProject n hn z) - (L y - L z) =
      -(c * fderiv ℝ f x (y - z)) • L n := by
    simp only [chartProject, map_sub, map_smul, hp, neg_smul, mul_sub, sub_smul, c]
    abel
  rw [hdiff, norm_smul, norm_neg, norm_mul]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hε.le)
  calc
    _ ≤ K * (‖c‖ * (ε * (C * ‖L y - L z‖)) * ‖L n‖) := by gcongr
    _ = _ := by
      calc
        _ = (K * (‖c‖ * ‖L n‖) * C) * ε * ‖L y - L z‖ := by ring
        _ = _ := by unfold ε; rw [mul_div_cancel₀ _ (by positivity)]

end RemovableSingularityLean.LocalGeometry
