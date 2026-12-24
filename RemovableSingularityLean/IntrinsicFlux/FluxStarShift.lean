/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStarShiftMeasurable
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnWeighted
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy of the curvature supremum after a full turn

§5. For starts where the test is nonzero, every
available terminal point lies in the interior of the working
region. Thus the measurable weight used in the shift estimate
equals the actual curvature supremum at that point.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory Filter Topology LocalGeometry OneSidedCurvature
open scoped Real ENNReal

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

private theorem flux_star_moment {K : Set E3} {H u : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) (hu : u ∈ Ioc (0:ℝ) (1/4)) (f : E3 → ℝ) :
    let s := fluxRadius S P d k
    let h := (S ∩ interior V).indicator (fun x => E (fluxCurvatureStar S s u x))
    let M := ∫⁻ y in S, fluxStarEnergy S s f u y ∂surfaceMeasure E3
    (∫⁻ x in fluxOmega S P d k, (E |f x| * h x)^2 ∂surfaceMeasure E3) ≤ M ∧
    (∫⁻ x in S, (E ‖gapBaseGradient S f x‖)^2 ∂surfaceMeasure E3) ≤ M := by
  intro s h M
  constructor
  · have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
    refine (lintegral_mono_set hΩ).trans (lintegral_mono ?_)
    intro x
    dsimp only
    by_cases hx : x ∈ S ∩ interior V
    · have hA := (flux_star_bounds hs hsel hu (show x ∈ S ∩ V from
        ⟨hx.1,interior_subset hx.2⟩)).1
      unfold h
      rw [indicator_of_mem hx,mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
        ← ENNReal.ofReal_pow hA,← ENNReal.ofReal_mul (sq_nonneg _),fluxStarEnergy,
        mul_comm (f x ^ 2)]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
    simp [h,hx]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_pow (norm_nonneg _),fluxStarEnergy]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

theorem flux_star_shift {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/4)) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let h := fun x => E (fluxCurvatureStar S s u x)
    let c₀ := E (2*π)
    let C := 2 * (c₀^2 + 1) * (1 + (E 8)^2 * c₀^2)
    (∫⁻ x in fluxOmega S P d k, (E |f x|)^2 *
      (fluxShiftPull F s (fun r => 2*π*r) h x)^2 ∂surfaceMeasure E3) ≤
      C * ∫⁻ y in S, fluxStarEnergy S s f u y ∂surfaceMeasure E3 := by
  intro s F h c₀ C
  let w := (S ∩ interior V).indicator h
  obtain ⟨hm,hsize⟩ := flux_star_cut hs hsel hu
  obtain ⟨h₁,h₂⟩ := flux_star_moment hs hsel hu f
  have hw := flux_turn_weighted hs hp ho hsel ha hb hd hl hc hf hbound (h := w) hm
    (C := E 8) ENNReal.ofReal_ne_top (fun x hx => hsize x hx.1) F (Or.inl rfl)
  refine le_trans (lintegral_mono_ae ?_) (hw.trans ((mul_le_mul_right (add_le_add h₁
    (mul_le_mul_right (mul_le_mul_right h₂ _) _)) _).trans_eq ?_))
  · filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hsel.1 (d := d) (k := k))]
      with x hx
    by_cases hn : f x = 0
    · simp [hn]
    have he := flux_star_pull_cut hsel ha hb hd hf hx.1 hn h
    rw [he]
    exact mul_le_mul_right (le_add_of_nonneg_left bot_le) _
  unfold C c₀
  ring

end RemovableSingularityLean.IntrinsicFlux
