/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Extension of the radial correction across critical levels

§7. Put d = γ² and q = P(n × R,n × R)/ρ. Then
g = (d/2) log(q/d), with zero value at d = 0. Both d and q have
vanishing differential there. Their quotient need not have a limit.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Filter Set Real Asymptotics
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {d q : E → ℝ} {l L : ℝ} {x : E}

local notation "D" => fderiv ℝ

@[expose] noncomputable def radialCorrection (d q : E → ℝ) (x : E) : ℝ :=
  (d x / 2) * log (q x / d x)

private theorem radial_ratio {a b : ℝ} (hl : 0 < l) (ha : 0 ≤ a)
    (hb : l*a ≤ b) (hb' : b ≤ L*a) :
    |log (b/a)| ≤ |log l| + |log L| ∧ |a/b| ≤ l⁻¹ := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,div_zero,log_zero,abs_zero,zero_div,abs_zero]
    constructor <;> positivity
  have hp := (mul_pos hl h).trans_le hb
  have hh := (le_div_iff₀ h).mpr hb
  have hu := (div_le_iff₀ h).mpr hb'
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [log_le_log hl hh,neg_le_abs (log l),abs_nonneg (log L)]
  · linarith only [log_le_log (div_pos hp h) hu,le_abs_self (log L),abs_nonneg (log l)]
  rw [abs_of_pos (div_pos h hp),div_le_iff₀ hp,← div_eq_inv_mul,le_div_iff₀' hl]
  exact hb

private theorem radial_zero (hs : IsOpen s) (hl : 0 < l)
    (hb : ∀ y ∈ s, 0 ≤ d y ∧ l*d y ≤ q y ∧ q y ≤ L*d y)
    (hx : x ∈ s) (h : d x = 0) : D d x = 0 ∧ D q x = 0 := by
  have hq : q x = 0 := by
    have H := hb x hx
    rw [h,mul_zero,mul_zero] at H
    exact le_antisymm H.2.2 H.2.1
  constructor
  · apply IsLocalMin.fderiv_eq_zero
    filter_upwards [hs.mem_nhds hx] with y hy
    exact h.le.trans (hb y hy).1
  apply IsLocalMin.fderiv_eq_zero
  filter_upwards [hs.mem_nhds hx] with y hy
  exact hq.le.trans ((mul_nonneg hl.le (hb y hy).1).trans (hb y hy).2.1)

theorem radial_correction_deriv (hs : IsOpen s) (hl : 0 < l)
    (hd : ContDiffOn ℝ 1 d s) (hq : ContDiffOn ℝ 1 q s)
    (hb : ∀ y ∈ s, 0 ≤ d y ∧ l*d y ≤ q y ∧ q y ≤ L*d y) (hx : x ∈ s) :
    HasFDerivAt (radialCorrection d q)
      (((log (q x / d x) - 1) / 2) • D d x + (d x / q x / 2) • D q x) x := by
  have hd' := ((hd.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hq' := ((hq.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  rcases (hb x hx).1.eq_or_lt with h|h
  · obtain ⟨h₁,h₂⟩ := radial_zero hs hl hb hx h.symm
    rw [h₁,h₂,smul_zero,smul_zero,add_zero]
    have hsmall := hd'.isLittleO
    simp only [h₁,zero_apply,← h,sub_zero] at hsmall
    apply HasFDerivAt.of_isLittleO
    simp only [radialCorrection,← h,zero_div,zero_mul,zero_apply,sub_zero]
    refine IsBigO.trans_isLittleO (IsBigO.of_bound (|log l| + |log L|) ?_) hsmall
    filter_upwards [hs.mem_nhds hx] with y hy
    obtain ⟨ha,hb,hc⟩ := hb y hy
    have H := (radial_ratio hl ha hb hc).1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2)),Real.norm_eq_abs,
      abs_of_nonneg ha,mul_comm _ (d y)]
    exact mul_le_mul (half_le_self ha) H (abs_nonneg _) ha
  have hp := (mul_pos hl h).trans_le (hb x hx).2.1
  have hf := (hd'.const_mul (1/2)).mul ((hq'.log hp.ne').sub (hd'.log h.ne'))
  refine (hf.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hd'.continuousAt.eventually_ne h.ne',hq'.continuousAt.eventually_ne hp.ne']
      with y hy hy'
    change d y / 2 * log (q y / d y) = (1/2 * d y) * (log (q y) - log (d y))
    rw [log_div hy' hy]
    ring
  ext w
  simp only [add_apply,smul_apply,
    sub_apply,Pi.sub_apply,smul_eq_mul,log_div hp.ne' h.ne']
  field_simp
  ring


theorem radial_correction_c1 (hs : IsOpen s) (hl : 0 < l)
    (hd : ContDiffOn ℝ 1 d s) (hq : ContDiffOn ℝ 1 q s)
    (hb : ∀ y ∈ s, 0 ≤ d y ∧ l*d y ≤ q y ∧ q y ≤ L*d y) :
    ContDiffOn ℝ 1 (radialCorrection d q) s := by
  have H := fun x hx => radial_correction_deriv hs hl hd hq hb (x := x) hx
  rw [show (1:ℕ∞ω) = 0 + 1 from (zero_add _).symm,contDiffOn_succ_iff_fderiv_of_isOpen hs,
    contDiffOn_zero]
  refine ⟨fun x hx => (H x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  intro x hx
  have hc := hd.contDiffAt (hs.mem_nhds hx)
  have he := hq.contDiffAt (hs.mem_nhds hx)
  apply ContinuousAt.continuousWithinAt
  rcases (hb x hx).1.eq_or_lt with h|h
  · obtain ⟨h₁,h₂⟩ := radial_zero hs hl hb hx h.symm
    let A := |log l| + |log L| + 1
    have H₀ : D (radialCorrection d q) x = 0 := by
      rw [(H x hx).fderiv,h₁,h₂,smul_zero,smul_zero,add_zero]
    rw [ContinuousAt,H₀]
    have ht : Tendsto (fun y => A * ‖D d y‖ + l⁻¹ * ‖D q y‖) (𝓝 x) (𝓝 0) := by
      have ha := ((hc.continuousAt_fderiv one_ne_zero).tendsto.norm.const_mul A).add
        ((he.continuousAt_fderiv one_ne_zero).tendsto.norm.const_mul l⁻¹)
      simpa only [h₁,h₂,norm_zero,mul_zero,add_zero] using ha
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hs.mem_nhds hx] with y hy
    obtain ⟨ha,hb,hc⟩ := hb y hy
    obtain ⟨hr,hr'⟩ := radial_ratio hl ha hb hc
    rw [(H y hy).fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold A
      linarith only [hr,abs_sub (log (q y/d y)) 1,show |(1 : ℝ)| = 1 from abs_one,
        abs_nonneg (log l),abs_nonneg (log L)]
    exact mul_le_mul_of_nonneg_right ((half_le_self (abs_nonneg _)).trans hr') (norm_nonneg _)
  have hp := (mul_pos hl h).trans_le (hb x hx).2.1
  have hg : ContDiffAt ℝ 1 (radialCorrection d q) x :=
    (hc.div_const 2).mul ((he.div hc h.ne').log (div_pos hp h).ne')
  exact hg.continuousAt_fderiv one_ne_zero

end RemovableSingularityLean.StableRemoval
