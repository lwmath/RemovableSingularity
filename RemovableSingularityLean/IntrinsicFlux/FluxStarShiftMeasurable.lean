/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxStarBounds
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnWeighted
import Mathlib.Tactic.Positivity

/-!
# Measurability of the weighted terminal curvature supremum

§5. Starts with a nonzero test have enough margin
for the terminal point to be in the interior of the working region.
On other starts the weight vanishes.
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

theorem flux_star_pull_cut {K : Set E3} {H : ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    {x : E3} (hx : x ∈ S) (hn : f x ≠ 0) (h : E3 → ℝ≥0∞) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    fluxShiftPull F s (fun r => 2*π*r) h x =
      fluxShiftPull F s (fun r => 2*π*r) ((S ∩ interior V).indicator h) x := by
  intro s F
  have hbuf := flux_shift_margin_one hd hsel hf x (subset_closure ⟨hx,hn⟩) hx
  by_cases hD : (2*π*s x,x) ∈ fluxShiftDomain F
  · let y := fluxShiftPoint F (2*π*s x,x)
    have hmap := (flux_shift_maps hsel ha hb.1).1
    have hxy : F (2*π*s x) x y := (hmap.2.2.1 _ _ _).mpr ⟨hD,rfl⟩
    have hdist : dist y x ≤ 2*π*s x := (dist_comm _ _).trans_le (flux_shift_dist ha hxy)
    have hi : y ∈ interior V :=
      mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (isOpen_ball.mem_nhds (mem_ball.mpr (hdist.trans_lt
          (lt_add_of_pos_right _ (by positivity : 0 < 13/4*d))))) (ball_subset_closedBall.trans hbuf))
    unfold fluxShiftPull
    rw [indicator_of_mem hD,indicator_of_mem hD,Function.comp_apply,Function.comp_apply]
    exact (indicator_of_mem (show y ∈ S ∩ interior V from
      ⟨(flux_shift_points ha hxy).2.1.1,hi⟩) h).symm
  simp [fluxShiftPull,hD]

theorem flux_star_shift_measurable {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (_hp : proper_in S U) (_ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (_hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/4)) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let h := fun x => E (fluxCurvatureStar S s u x)
    AEMeasurable (fun x => (E |f x|)^2 * (fluxShiftPull F s (fun r => 2*π*r) h x)^2)
      ((surfaceMeasure E3).restrict (fluxOmega S P d k)) := by
  intro s F h
  let Ω := fluxOmega S P d k
  let μ := (surfaceMeasure E3).restrict Ω
  let w := (S ∩ interior V).indicator h
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  have hsub : Ω ⊆ S := fun _ hx => hx.1
  have hfm : AEMeasurable (fun x => E |f x|) μ :=
    ((hl.choose_spec.continuousOn.abs.mono hsub).aemeasurable hΩ).ennreal_ofReal
  have hm : Measurable w := (flux_star_cut hs hsel hu).1
  have hmap := (flux_shift_maps hsel ha hb.1).1
  have hw : AEMeasurable (fluxShiftPull F s (fun r => 2*π*r) w) μ :=
    ((hm.comp hmap.2.1).indicator hmap.1).comp_aemeasurable
      ((aemeasurable_const.mul (flux_shift_radius_measurable hs hsel.1 d k)).prodMk
        measurable_id.aemeasurable)
  refine ((hfm.pow_const 2).mul (hw.pow_const 2)).congr ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx
  by_cases hn : f x = 0
  · simp [hn]
  have he := flux_star_pull_cut hsel ha hb hd hf hx.1 hn h
  exact congrArg (fun z : ℝ≥0∞ => (E |f x|)^2 * z^2) he.symm

end RemovableSingularityLean.IntrinsicFlux
