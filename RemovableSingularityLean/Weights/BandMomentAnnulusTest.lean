/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCutFamily
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Support in the rescaled window

§7. Cap the dilation at one, keeping the support
inside the same compact annulus even for the first few scales.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Topology

theorem band_moment_annulus_test {S : Set E3} {M : ℝ} {j : ℕ} {δ : ℕ → ℝ}
    (hs : embedded_surface S) (hj : 0 < j) (hM : 400*j+8 ≤ M)
    (n : ℕ) {v : E3 → ℝ} (hv : LocallyLipschitzOn S v)
    (hz : ∀ x ∈ S, (x ∉ countCore S M δ j ∨ ‖x‖ < growthRadius n / 2 ∨
      2 * growthRadius n < ‖x‖) → v =ᶠ[𝓝[S] x] fun _ => 0) :
    let U := countCore S M δ j
    let R := min 1 (16 * growthRadius n)
    let V := {y : E3 | R • y ∈ S} ∩ {y | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let c := fun y => v (R • y)
    0 < R ∧ R ≤ 1 ∧ embedded_surface V ∧ LocallyLipschitzOn V c ∧
    (∀ y ∈ V, (R • y ∉ U ∨ ‖y‖ < 1/32 ∨ 1/8 < ‖y‖) →
      c =ᶠ[𝓝[V] y] fun _ => 0) ∧
    ∀ x ∈ U, V.indicator c (R⁻¹ • x) = v x := by
  intro U R V c
  have hr : 0 < growthRadius n := exp_pos _
  have hR : 0 < R := by unfold R; positivity
  have h₀ : embedded_surface {y : E3 | R • y ∈ S} := by
    change embedded_surface ((fun y : E3 => R • y) ⁻¹' S)
    simpa only [zero_add] using embedded_surface_dilation (p := 0) hR hs
  have ho : IsOpen {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let d : E3 →L[ℝ] E3 := R • ContinuousLinearMap.id ℝ E3
  have ht (y) (hy : y ∈ V) : Tendsto d (𝓝[V] y) (𝓝[S] (d y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.continuous.continuousWithinAt,
      Filter.Eventually.mono self_mem_nhdsWithin fun _ h => h.1⟩
  have hsmall (x) (hx : x ∈ U) : ‖x‖ < 1/8 := by
    apply (log_lt_log_iff hx.1.2.1 (by norm_num : (0:ℝ) < 1/8)).mp
    rw [log_div one_ne_zero (by norm_num),log_one]
    have h := hx.1.2.2.1
    unfold logRadius at h
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [h,hM,hj',log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have he (y : E3) (hy : R • y ∈ S)
      (hp : R • y ∉ U ∨ ‖y‖ < 1/32 ∨ 1/8 < ‖y‖) :
      v =ᶠ[𝓝[S] (R • y)] fun _ => 0 := by
    apply hz _ hy
    by_cases h : R • y ∈ U
    · right
      have hh := hsmall _ h
      rw [norm_smul,Real.norm_of_nonneg hR.le] at hh ⊢
      rcases hp.resolve_left (not_not.mpr h) with h'|h'
      · left
        have hn : R ≤ 16 * growthRadius n := min_le_right _ _
        linarith only [hn,mul_lt_mul_of_pos_left h' hR]
      right
      rcases min_choice (1:ℝ) (16 * growthRadius n) with hl|hl
      · change R = 1 at hl
        rw [hl,one_mul] at hh
        exact (h'.not_ge hh.le).elim
      change R = 16 * growthRadius n at hl
      linarith only [hl,mul_lt_mul_of_pos_left h' hR]
    exact Or.inl h
  refine ⟨hR,min_le_left _ _,h₀.inter_open ho,?_,?_,?_⟩
  · intro y hy
    obtain ⟨K,T,hT,hl⟩ := hv (x := d y) hy.1
    exact ⟨_,d ⁻¹' T,ht y hy hT,hl.comp d.lipschitzWith.lipschitzOnWith (fun _ h => h)⟩
  · intro y hy hp
    exact (ht y hy).eventually (he y hy.1 hp)
  intro x hx
  by_cases h : R⁻¹ • x ∈ V
  · rw [indicator_of_mem h]
    exact congrArg v (smul_inv_smul₀ hR.ne' x)
  rw [indicator_of_notMem h]
  have hxS : R • R⁻¹ • x ∈ S := by rw [smul_inv_smul₀ hR.ne']; exact hx.1.1
  have hp : ‖R⁻¹ • x‖ < 1/32 ∨ 1/8 < ‖R⁻¹ • x‖ := by
    by_contra! h'
    exact h ⟨hxS,by linarith only [h'.1],by linarith only [h'.2]⟩
  have hz' := (he _ hxS (Or.inr hp)).self_of_nhdsWithin hxS
  rwa [smul_inv_smul₀ hR.ne',eq_comm] at hz'

end RemovableSingularityLean.Weights
