/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnMoment
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnWeighted
import RemovableSingularityLean.IntrinsicFlux.FluxEnergyFinite
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform energy bounds for the curvature and gradient shifts

§5. The same set of levels supports both directions.
The coefficients are numerical. Compact support gives finite energy,
so the moment estimates here also give finite integrals.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


private theorem curvature_shift_cut {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let W := fun x => E ‖gapBaseGradient S f x‖
    let h := fluxTurnCurvature S V
    let c₀ := E (2*π)
    let C := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
    let M := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    c₀^2 * M < ⊤ ∧ C * M < ⊤ ∧
    ∀ R ∈ ({F,fun t x y => F t y x} : Set (ℝ → E3 → E3 → Prop)),
      (∫⁻ x in fluxOmega S P d k, (fluxShiftIntegral R s W x / E (s x))^2 ∂surfaceMeasure E3) ≤
        c₀^2 * M ∧
      (∫⁻ x in fluxOmega S P d k, (E |f x|)^2 * ((fluxShiftIntegral R s h x / E (s x))^2 +
        (fluxShiftPull R s (fun r => 2*π*r) h x)^2) ∂surfaceMeasure E3) ≤ C * M := by
  intro s F W h c₀ C M
  have hM : M < ⊤ := (flux_energy_finite hs hl hc).2
  have hc₀ : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hC : C ≠ ⊤ := by unfold C; finiteness
  obtain ⟨hm,_,hh⟩ := flux_turn_curvature hs hsel
  have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
  obtain ⟨h₁,h₂⟩ := flux_turn_moment S V _ f hΩ
  refine ⟨ENNReal.mul_lt_top (by finiteness) hM,ENNReal.mul_lt_top hC.lt_top hM,?_⟩
  intro R hR
  refine ⟨(flux_turn_gradient hs hp ho hsel ha hb hd hl hc hf R hR).trans
    (mul_le_mul_right h₂ _),?_⟩
  have hw := flux_turn_weighted hs hp ho hsel ha hb hd hl hc hf hbound hm
    (C := E 8) ENNReal.ofReal_ne_top (fun x hx => hh x hx.1) R hR
  refine hw.trans ((mul_le_mul_right (add_le_add h₁
    (mul_le_mul_right (mul_le_mul_right h₂ _) _)) _).trans_eq ?_)
  unfold C M c₀
  ring

theorem flux_curvature_shift {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let W := fun x => E ‖gapBaseGradient S f x‖
    let h := fun x => E (1 + gapBaseCurvature S x)
    let c₀ := E (2*π)
    let C := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
    let M := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
    c₀^2 * M < ⊤ ∧ C * M < ⊤ ∧
    ∀ R ∈ ({F,fun t x y => F t y x} : Set (ℝ → E3 → E3 → Prop)),
      (∫⁻ x in fluxOmega S P d k, (fluxShiftIntegral R s W x / E (s x))^2 ∂surfaceMeasure E3) ≤
        c₀^2 * M ∧
      (∫⁻ x in fluxOmega S P d k, (E |f x|)^2 * ((fluxShiftIntegral R s h x / E (s x))^2 +
        (fluxShiftPull R s (fun r => 2*π*r) h x)^2) ∂surfaceMeasure E3) ≤ C * M := by
  intro s F W h c₀ C M
  obtain ⟨h₁,h₂,he⟩ := curvature_shift_cut hs hp ho hsel ha hb hd hl hc hf hbound
  refine ⟨h₁,h₂,?_⟩
  intro R hR
  refine ⟨(he R hR).1,le_trans (le_of_eq (lintegral_congr_ae ?_)) (he R hR).2⟩
  filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hsel.1 (d := d) (k := k))]
    with x hx
  by_cases hn : f x = 0
  · simp [hn]
  have hbuf := flux_shift_margin_one hd hsel hf x (subset_closure ⟨hx.1,hn⟩) hx.1
  obtain ⟨hfm,hgm⟩ := flux_shift_maps hsel ha hb.1
  have hm : FluxShiftMap R ∧ ∀ t y, R t x y → y ∈ S ∧ dist y x ≤ t := by
    rcases hR with rfl | hr
    · exact ⟨hfm,fun _ _ h => ⟨(flux_shift_points ha h).2.1.1,
        (dist_comm _ _).trans_le (flux_shift_dist ha h)⟩⟩
    rw [mem_singleton_iff.mp hr]
    exact ⟨hgm,fun _ _ h => ⟨(flux_shift_points ha h).1.1,flux_shift_dist ha h⟩⟩
  have hw (t) (ht : t ≤ 2*π*s x) : fluxShiftPull R s (fun _ => t) h x =
      fluxShiftPull R s (fun _ => t) (fluxTurnCurvature S V) x := by
    by_cases hD : (t,x) ∈ fluxShiftDomain R
    · let y := fluxShiftPoint R (t,x)
      obtain ⟨hS,hdist⟩ := hm.2 t y ((hm.1.2.2.1 _ _ _).mpr ⟨hD,rfl⟩)
      have hi : y ∈ interior V :=
        mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
          (isOpen_ball.mem_nhds (mem_ball.mpr ((hdist.trans ht).trans_lt
            (lt_add_of_pos_right _ (by positivity : 0 < 13/4*d))))) (ball_subset_closedBall.trans hbuf))
      unfold fluxShiftPull
      rw [indicator_of_mem hD,indicator_of_mem hD,Function.comp_apply,Function.comp_apply]
      exact (indicator_of_mem (show y ∈ S ∩ interior V from ⟨hS,hi⟩) _).symm
    simp [fluxShiftPull,hD]
  have hi : fluxShiftIntegral R s h x = fluxShiftIntegral R s (fluxTurnCurvature S V) x :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => hw t ht.2
  have ht : fluxShiftPull R s (fun r => 2*π*r) h x =
      fluxShiftPull R s (fun r => 2*π*r) (fluxTurnCurvature S V) x := hw _ le_rfl
  rw [hi,ht]

end RemovableSingularityLean.IntrinsicFlux
