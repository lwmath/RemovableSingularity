/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhitePlane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Nearby points of the limiting great circle

§3. Minimize distance to the next direction with a fixed
penalty on tilt. A nearby trial point keeps the minimizer off both
rims. The projected first variation and the radial angle control the
tangential and normal parts of the error separately.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3} {hs : embedded_surface S} {x n w : E3} {r c : ℝ}

theorem white_projection_continuousOn (hs : embedded_surface S) (a : E3) :
    ContinuousOn (fun z => surfaceProjection hs z a) S := by
  intro z hz
  obtain ⟨N, hd, he⟩ := local_projection_normal hs hz
  have hc : ContinuousAt (fun y => a - ⟪a, N y⟫ • N y) z :=
    continuousAt_const.sub (((continuousAt_const (y := a)).inner (𝕜 := ℝ) hd.continuousAt).smul hd.continuousAt)
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ((he.self_of_nhds hz).2.1 a)
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with y hy h
  exact (h hy).2.1 a

private theorem target_normal (hs : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪w, n⟫ = 0) :
    ‖w - surfaceProjection hs x w‖ ≤ ‖surfaceProjection hs x n‖ := by
  obtain ⟨m, φ, h⟩ := exists_normal_chart hs hx
  have he : ‖m - ⟪m, n⟫ • n‖ = ‖n - ⟪n, m⟫ • m‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm n m, hn, h.1]
  have hb := abs_real_inner_le_norm w (m - ⟪m, n⟫ • n)
  rw [inner_sub_right, real_inner_smul_right, ho, mul_zero, sub_zero, hw, one_mul, he] at hb
  rwa [h.project hs, h.project hs, sub_sub_cancel, norm_smul, Real.norm_eq_abs, h.1, mul_one]

private theorem target_deriv {γ : ℝ → E3} {v : E3} (he : γ 0 = x) (hd : HasDerivAt γ v 0) :
    HasDerivAt ((fun z => ‖r⁻¹ • z - w‖ ^ 2 / 2) ∘ γ) ⟪r⁻¹ • (r⁻¹ • x - w), v⟫ 0 := by
  have hu := (((hd.const_smul r⁻¹).sub_const w).norm_sq).div_const (2 : ℝ)
  rw [Pi.smul_apply, he, real_inner_smul_right] at hu
  rw [real_inner_smul_left]
  convert hu using 1
  · rfl
  · ring

private theorem target_estimate (hs : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hr : 0 < r) (hc : 0 ≤ c)
    (hmin : IsLocalMinOn (fun z => ‖r⁻¹ • z - w‖ ^ 2 / 2 +
      c * ‖surfaceProjection hs z n‖ ^ 2) S x) :
    ‖surfaceProjection hs x (r⁻¹ • x - w)‖ ≤ 2 * c * (r * gapBaseCurvature S x) := by
  have hu := white_tilt_first_variation hs hx hn hc (w := r⁻¹ • (r⁻¹ • x - w))
    (F := fun z => ‖r⁻¹ • z - w‖ ^ 2 / 2) (fun _ => target_deriv) hmin
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr] at hu
  exact hu.trans_eq (by ring)

private theorem target_interior (hr : 0 < r) (hw : ‖w‖ = 1)
    (hd : ‖r⁻¹ • x - w‖ < 1 / 2) : ‖x‖ ∈ Ioo (r / 2) (2 * r) := by
  have he := (abs_norm_sub_norm_le _ _).trans_lt hd
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hw, abs_lt] at he
  have h₁ := (lt_inv_mul_iff₀ hr).mp (show 1 / 2 < r⁻¹ * ‖x‖ by linarith)
  have h₂ := (inv_mul_lt_iff₀ hr).mp (show r⁻¹ * ‖x‖ < 2 by linarith)
  exact ⟨by linarith, by linarith⟩

private theorem target_error (hs : embedded_surface S) (hx : x ∈ S)
    (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪w, n⟫ = 0)
    {z : E3} {η : ℝ} (ht : ‖surfaceProjection hs x n‖ < η)
    (he : ‖z - surfaceProjection hs x z‖ ≤ η)
    (hp : ‖surfaceProjection hs x (z - w)‖ ≤ η) : ‖z - w‖ < 3 * η := by
  have hb := (target_normal hs hx hn hw ho).trans_lt ht
  rw [map_sub] at hp
  have hu := norm_sub_le_norm_sub_add_norm_sub z (surfaceProjection hs x z) w
  have hv := norm_sub_le_norm_sub_add_norm_sub (surfaceProjection hs x z) (surfaceProjection hs x w) w
  rw [norm_sub_rev (surfaceProjection hs x w) w] at hv
  linarith only [hu, hv, he, hp, hb]

/-- The trial point controls distance to a new direction only coarsely.
Small scale improves it to the prescribed accuracy while keeping the
same plane. The coefficient is fixed before the radius is chosen. -/
theorem white_advance (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hw : ‖w‖ = 1) (ho : ⟪w, n⟫ = 0) {η : ℝ} (hη : 0 < η) (hr : 0 < r) :
    let K := {z ∈ S | ‖z‖ ∈ Icc (r / 2) (2 * r)}
    IsCompact K →
    (∀ z ∈ K, 2 * (η ^ 2)⁻¹ * (r * gapBaseCurvature S z) ≤ η ∧
      ‖r⁻¹ • z - surfaceProjection hs z (r⁻¹ • z)‖ ≤ η) →
    x ∈ K → ‖r⁻¹ • x - w‖ < 1 / 4 → ‖surfaceProjection hs x n‖ < η / 4 →
    ∃ z ∈ K, ‖r⁻¹ • z - w‖ < 3 * η ∧ ‖surfaceProjection hs z n‖ < η := by
  intro K hK hsmall hx hd ht
  let c := (η ^ 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let F := fun z => ‖r⁻¹ • z - w‖ ^ 2 / 2 + c * ‖surfaceProjection hs z n‖ ^ 2
  have hf : ContinuousOn F K := by
    have hu := (white_projection_continuousOn hs n).mono (show K ⊆ S from fun _ h => h.1)
    exact (show Continuous (fun z : E3 => ‖r⁻¹ • z - w‖ ^ 2 / 2) by fun_prop).continuousOn.add
      (continuousOn_const.mul (hu.norm.pow 2))
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨x, hx⟩ hf
  have hv : F z < 1 / 8 := by
    apply (show F z ≤ F x from hmin hx).trans_lt
    have h₁ := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hd
    have h₂ := mul_lt_mul_of_pos_left ((sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr ht) hc
    have h₃ : c * (η / 4) ^ 2 = 1 / 16 := by unfold c; field_simp; ring
    unfold F
    linarith only [h₁, h₂, h₃]
  unfold F at hv
  have hdist : ‖r⁻¹ • z - w‖ < 1 / 2 := by
    apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
    linarith only [hv, mul_nonneg hc.le (sq_nonneg ‖surfaceProjection hs z n‖)]
  have htilt : ‖surfaceProjection hs z n‖ < η := by
    apply (sq_lt_sq₀ (norm_nonneg _) hη.le).mp
    have h₁ : c * ‖surfaceProjection hs z n‖ ^ 2 < 1 := by
      linarith only [hv, sq_nonneg ‖r⁻¹ • z - w‖]
    exact (inv_mul_lt_iff₀ (sq_pos_of_pos hη)).mp h₁ |>.trans_eq (mul_one _)
  have hi := target_interior hr hw hdist
  have hl : IsLocalMinOn F S z := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_norm.continuousAt (isOpen_Ioo.mem_nhds hi))]
      with y hy hy'
    exact hmin ⟨hy, Ioo_subset_Icc_self hy'⟩
  have hp := target_estimate hs hz.1 hn hr hc.le (w := w) hl
  exact ⟨z, hz, target_error hs hz.1 hn hw ho htilt (hsmall z hz).2
    (hp.trans (hsmall z hz).1), htilt⟩

end RemovableSingularityLean.RemovalCriteria
