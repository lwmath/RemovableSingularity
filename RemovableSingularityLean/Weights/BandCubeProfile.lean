/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentComparison
public import RemovableSingularityLean.Weights.BandCubeCover
public import RemovableSingularityLean.Weights.BandRareLater
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Radial density and the optional profile on a retained cube

§6. Compare the capped radii in both directions. The
threshold is independent of the transition radius and of the choice
of profile. The log radius estimate also controls the mixed term.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real OneSidedCurvature LocalGeometry RemovalCriteria
open scoped ContDiff

theorem band_cube_profile {S : Set E3} {δ : ℕ → ℝ} {i j : ℕ} {ξ : ℝ}
    (h : bandNeighbors S) (hd : ∀ l, 0 < δ l)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ 1/4) (hij : i < j) (hξ : 0 < ξ) :
    ∀ᶠ M : ℝ in atTop, ∀ (t : ℝ) (u : Fin 3 → ℝ),
      let d := relativeCurvatureRadius S
      let V := {x ∈ S ∩ countBand M j | bandCutoff (δ j*M) ≤ d x}
      let p := bandIntermediate (δ (i+1)*M)
      ∀ y ∈ V, ∀ x ∈ V, bandCube p t u x = bandCube p t u y →
        |log (d x) - log (d y)| ≤ ξ ∧
        ∀ {φ : ℝ → ℝ} {η : ℝ}, ContDiff ℝ ∞ φ → Monotone φ →
          (∀ z, z ≤ -1 → φ z = 0) → (∀ z, 0 ≤ z → φ z = 1) → η ∈ Ioc (0:ℝ) 1 →
          ∀ (s : ℝ) (P : E3 → ℝ), P = (fun _ => 1) ∨ P = (fun z => bandPsi φ η s (d z)) →
          ‖y‖ ^ (-2 : ℝ) * P y ≤ (‖x‖ ^ (-2 : ℝ) * P x) * exp ξ := by
  obtain ⟨_,_,_,_,H⟩ := h
  filter_upwards [H _ (hd (i+1)) (2*exp 1) (ξ/4) (by positivity),
    eventually_ge_atTop (0:ℝ)] with M hM hm
  intro t u d V p y hy x hx he
  let R := fun z : E3 => cappedRadius S (‖z‖/100) z
  have hp : 0 < p := by unfold p; rw [band_intermediate];exact exp_pos _
  have hn (z) (hz : z ∈ V) : 0 < ‖z‖ := hz.1.2.1
  have hd' (z) (hz : z ∈ V) : 0 < d z := lt_of_lt_of_le (exp_pos _) hz.2
  have hr (z) (hz : z ∈ V) : 0 < R z := by
    have hpos : 0 * ‖z‖ < R z := (lt_div_iff₀ (hn z hz)).mp (hd' z hz)
    simpa only [zero_mul] using hpos
  have hdir (z) (hz : z ∈ V) (w) (hw : w ∈ V)
      (heq : bandCube p t u w = bandCube p t u z) :
      log ‖w‖ - log ‖z‖ ≤ ξ/4 ∧ log (R w) - log (R z) ≤ ξ/4 := by
    have hc := (band_rare_nesting hd hstep hm hij hz.1 hz.2).2.1
    have ht : 0 < bandCutoff (δ (i+1)*M) := exp_pos _
    obtain ⟨hr₁,hr₂⟩ := (hM z ⟨hz.1.1,count_band_subset _ _ hz.1.2⟩).1
      (by linarith only [ht,hc]) w hw.1.1 (band_cube_diameter hp (hn z hz) heq)
    rw [← log_div (hn w hw).ne' (hn z hz).ne',← log_div (hr w hw).ne' (hr z hz).ne']
    exact ⟨(log_le_sub_one_of_pos (div_pos (hn w hw) (hn z hz))).trans (abs_le.mp hr₁).2,
      (log_le_sub_one_of_pos (div_pos (hr w hw) (hr z hz))).trans (abs_le.mp hr₂).2⟩
  have h₁ := hdir y hy x hx he
  have h₂ := hdir x hx y hy he.symm
  have hlog : |log (d x) - log (d y)| ≤ ξ/2 := by
    change |log (R x/‖x‖) - log (R y/‖y‖)| ≤ _
    rw [log_div (hr x hx).ne' (hn x hx).ne',log_div (hr y hy).ne' (hn y hy).ne',abs_le]
    constructor <;> linarith only [h₁,h₂]
  refine ⟨hlog.trans (by linarith only [hξ]),?_⟩
  intro φ η hc hmon hl hu hη s P hP
  have hprof : 0 ≤ P y ∧ P y ≤ exp (ξ/2) * P x := by
    rcases hP with rfl|rfl
    · exact ⟨zero_le_one,by simp only [mul_one];exact one_le_exp_iff.mpr (by positivity)⟩
    rw [abs_sub_comm] at hlog
    refine ⟨(exp_pos _).le,(band_psi_log_ratio hc hmon hl hu hη.1 (hd' y hy)
      (hd' x hx) hlog s).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_of_le_one_left (by positivity) hη.2)) (exp_pos _).le
  have hr' : ‖y‖ ^ (-2 : ℝ) ≤ ‖x‖ ^ (-2 : ℝ) * exp (ξ/2) := by
    rw [rpow_def_of_pos (hn y hy),rpow_def_of_pos (hn x hx),← exp_add,exp_le_exp]
    linarith only [h₁.1]
  refine (mul_le_mul hr' hprof.2 hprof.1 (by positivity)).trans_eq ?_
  rw [mul_comm (exp (ξ/2)) (P x),mul_mul_mul_comm,← exp_add,add_halves]

end RemovableSingularityLean.Weights
