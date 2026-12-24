/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusScale
public import RemovableSingularityLean.Weights.BandMomentAnnulus
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
import RemovableSingularityLean.OneSidedCurvature.MassRadiusInter
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic comparison on the support of the annular cutoff

§7. The constant depends only on the
two cell parameters. The same bound holds at the zeros where the
cutoff gradient is nonzero.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria Real

private theorem band_moment_annulus_log {S : Set E3} {R d k s : ℝ} {y : E3}
    (hs : embedded_surface S) (hR : R ∈ Ioc (0:ℝ) 1) (hd : d ∈ Ioc (0:ℝ) (1/4096))
    (hk : 0 < k) (hy : R • y ∈ S) (hlo : 1/32 ≤ ‖y‖) (hhi : ‖y‖ ≤ 1/8) :
    let V := {z : E3 | R • z ∈ S}
    let q := cappedRadius V d y
    let x := R • y
    let D := relativeCurvatureRadius S x
    k * q / 20 ≤ s → s ≤ 5/4 * q →
    0 < s ∧ s ≤ (5/4)*(‖x‖/R)*D ∧ |log D - log s| ≤ log (640/(k*d)) := by
  intro V q x D h₁ h₂
  have hr := hR.1
  have hx : ‖x‖ = R * ‖y‖ := by rw [show x = R • y from rfl,norm_smul,Real.norm_of_nonneg hr.le]
  have h₀ : 0 < ‖x‖ := by rw [hx];exact mul_pos hr (lt_of_lt_of_le (by norm_num) hlo)
  have hp := cappedRadius_pos hs (by positivity : 0 < ‖x‖/100) hy
  have hD : 0 < D := div_pos hp h₀
  have he : cappedRadius S (‖x‖/100) x = R * (‖y‖ * D) := by
    rw [← mul_assoc,← hx]
    exact (mul_div_cancel₀ _ h₀.ne').symm
  have h := band_moment_annulus_scale hs hR hd hy hlo hhi
  change d * cappedRadius S (‖x‖/100) x ≤ R * q ∧ R * q ≤ cappedRadius S (‖x‖/100) x at h
  rw [he,mul_left_comm d] at h
  have hq := (mul_le_mul_iff_right₀ hr).mp h.2
  have hq' := (mul_le_mul_iff_right₀ hr).mp h.1
  have hb : d * (1/32 * D) ≤ q :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo hD.le) hd.1.le).trans hq'
  have ht := hd.1
  have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hb
  have h₃ : 0 < s := lt_of_lt_of_le (by positivity) h₁
  have h₄ : s ≤ (5/4)*‖y‖*D := by
    rw [mul_assoc]
    exact h₂.trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  have h₅ : s ≤ D := h₄.trans (mul_le_of_le_one_left hD.le (by linarith only [hhi]))
  refine ⟨h₃,?_,?_⟩
  · rw [hx,mul_div_cancel_left₀ _ hr.ne']
    exact h₄
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log h₃ h₅)),← log_div hD.ne' h₃.ne']
  refine log_le_log (div_pos hD h₃) ((div_le_div_iff₀ h₃ (mul_pos hk ht)).mpr ?_)
  calc
    D*(k*d) = 640*(k*(d*(1/32 * D))/20) := by ring
    _ ≤ 640*s := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk.le) (by norm_num)).trans h₁)
      (by norm_num)

theorem band_moment_annulus_radius {d k : ℝ} (hd : d ∈ Ioc (0:ℝ) (1/4096)) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set E3} {R H : ℝ} {P : Set E3}
      {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ},
    embedded_surface S → R ∈ Ioc (0:ℝ) 1 →
    let W := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let S' := {y : E3 | R • y ∈ S} ∩ W
    FluxTurnSelection S' V K H d k P A T →
    ∀ {c : E3 → ℝ}, (∀ y ∈ S', c y ≠ 0 ∨ gapBaseGradient S' c y ≠ 0 →
      1/32 ≤ ‖y‖ ∧ ‖y‖ ≤ 1/8) →
    ∀ x : E3, let y := R⁻¹ • x
    let s := fluxRadius S' P d k y
    let D := relativeCurvatureRadius S x
    S'.indicator c y ≠ 0 ∨ (‖x‖/R)*S'.indicator (fun z => ‖gapBaseGradient S' c z‖) y ≠ 0 →
      0 < s ∧ s ≤ B*(‖x‖/R)*D ∧ |log D - log s| ≤ B := by
  let B := max (5/4) (log (640/(k*d)))
  refine ⟨B,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro S R H P A T hs hR W V K S' hsel c hc x y s D h
  have hy : y ∈ S' := by
    by_contra hy
    simp only [indicator_of_notMem hy,mul_zero,ne_eq,not_true_eq_false,or_self] at h
  rw [indicator_of_mem hy,indicator_of_mem hy] at h
  obtain ⟨hlo,hhi⟩ := hc y hy (h.imp_right fun h' => norm_ne_zero_iff.mp (right_ne_zero_of_mul h'))
  obtain ⟨_,_,hKW,_,_,hm,_,hb⟩ := band_moment_annulus_margins hd.2
  have hv : y ∈ V := hb y hlo hhi (mem_closedBall_self (by have := hd.1; positivity))
  have ho : IsOpen W := by
    change IsOpen {z : E3 | 1/64 < ‖z‖ ∧ ‖z‖ < 1/4}
    have hn : Continuous (fun z : E3 => ‖z‖) := continuous_norm
    exact (isOpen_lt (continuous_const (y := (1:ℝ)/64)) hn).inter
      (isOpen_lt hn (continuous_const (y := (1:ℝ)/4)))
  have hc' : embedded_surface {z : E3 | R • z ∈ S} := by
    change embedded_surface ((fun z : E3 => R • z) ⁻¹' S)
    simpa only [zero_add] using embedded_surface_dilation (p := 0) hR.1 hs
  have he := cappedRadius_inter hc' ho
    (ball_subset_closedBall.trans ((hm y hv).trans (hKW.trans inter_subset_left)))
  obtain ⟨_,h₁,h₂,_⟩ := hsel.2.2.2.2.2.2.1 y ⟨hy,hv⟩
  change cappedRadius S' d y = _ at he
  rw [he] at h₁ h₂
  have h' := band_moment_annulus_log hs hR hd hk hy.1 hlo hhi h₁ h₂
  rw [show R • y = x from smul_inv_smul₀ hR.1.ne' x] at h'
  have hD : 0 ≤ D := div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  exact ⟨h'.1,h'.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (div_nonneg (norm_nonneg _) hR.1.le)) hD),
    h'.2.2.trans (le_max_right _ _)⟩

end RemovableSingularityLean.Weights
