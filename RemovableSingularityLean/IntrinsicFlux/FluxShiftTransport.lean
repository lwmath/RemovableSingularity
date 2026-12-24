/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftPull

/-!
# Exact integration of both translated weights near the support

§5. The target of a forward shift is restricted only
to the backward domain. The corresponding restriction is null for
the integral by the almost everywhere travel result, also for the
reverse shift.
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

private theorem shift_restrict {S V : Set E3} {d : ℝ} {μ : Measure E3}
    (R : E3 → E3 → Prop) {w : E3 → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hc : ∀ᵐ x ∂μ, w x ≠ 0 → ∃ y, R x y)
    (hb : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    ∃ v : E3 → ℝ≥0∞, v =ᵐ[μ] w ∧ AEMeasurable v μ ∧
      (∀ x ∈ S, v x ≠ 0 → closedBall x (13/4*d) ⊆ V) ∧
      (∀ x, v x ≠ 0 → ∃ y, R x y) ∧ ∀ x y, R x y → v x = w x := by
  let D₀ := {x | ∃ y, R x y}
  have he : D₀.indicator w =ᵐ[μ] w := by
    filter_upwards [hc] with x hx
    by_cases h : w x = 0
    · simp [Set.indicator,h]
    exact indicator_of_mem (show x ∈ D₀ from hx h) _
  refine ⟨_,he,hw.congr he.symm,?_,?_,fun x y h =>
    indicator_of_mem (show x ∈ D₀ from ⟨y,h⟩) _⟩
  · intro x hx h
    apply hb x hx
    intro h'
    exact h (by simp [Set.indicator,h'])
  intro x h
  by_contra hn
  exact h (indicator_of_notMem (show x ∉ D₀ from hn) _)

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_shift_transport {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {t : ℝ → ℝ} (ht : Measurable t) (hn : ∀ r, 0 ≤ r → 0 ≤ t r)

    {w : E3 → ℝ≥0∞} (hw : Measurable w) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let G := fun t x y => F t y x
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    (∀ x ∈ S, w x ≠ 0 → closedBall x (t (s x) + 13/4*d) ⊆ V) →
    (∫⁻ x, fluxShiftPull F s t w x ∂μ) = (∫⁻ x, w x ∂μ) ∧
    (∫⁻ x, fluxShiftPull G s t w x ∂μ) = ∫⁻ x, w x ∂μ := by
  intro s F G μ hbuf
  have hc := flux_shift_on_support hs hsel ha hb ht hn hw.aemeasurable hbuf
  have hbw (x) (hx : x ∈ S) (h : w x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (le_add_of_nonneg_left (hn _ ENNReal.toReal_nonneg))).trans
      (hbuf x hx h)
  obtain ⟨hf,hg⟩ := flux_shift_maps hsel ha hb.1
  have hsm := flux_shift_radius_measurable hs hsel.1 d k
  constructor
  · obtain ⟨hm,hb',hc',he⟩ := flux_shift_pull hf hsm ht hw hbuf (fun _ _ h =>
      ⟨(flux_shift_points ha h).2.1.1,(flux_shift_points ha h).2.2.2.1,
        (dist_comm _ _).trans_le (flux_shift_dist ha h)⟩)
    obtain ⟨v,hv,hmv,hbv,hcv,hev⟩ := shift_restrict (fun y x => F (t (s y)) x y)
      (μ := μ) hw.aemeasurable (hc.mono fun _ h h' => (h h').2) hbw
    refine (flux_shift_area ha hsel.1 hb.1 hn hb' hbv hm hmv
      (fun x _ h => hc' x h) ?_ ?_).trans (lintegral_congr_ae hv)
    · intro x y h
      refine (he x y h).trans (hev y x ?_).symm
      rw [← show s x = s y from (flux_shift_points ha h).2.2.2.1]
      exact h
    intro y _ h
    obtain ⟨x,hx⟩ := hcv y h
    refine ⟨x,?_⟩
    change F (t (s x)) x y
    rw [show s x = s y from (flux_shift_points ha hx).2.2.2.1]
    exact hx
  obtain ⟨hm,hb',hc',he⟩ := flux_shift_pull hg hsm ht hw hbuf (fun _ _ h =>
    ⟨(flux_shift_points ha h).1.1,(flux_shift_points ha h).2.2.2.1.symm,flux_shift_dist ha h⟩)
  obtain ⟨v,hv,hmv,hbv,hcv,hev⟩ := shift_restrict (fun x => F (t (s x)) x)
    (μ := μ) hw.aemeasurable (hc.mono fun _ h h' => (h h').1) hbw
  symm
  refine (lintegral_congr_ae hv.symm).trans
    (flux_shift_area ha hsel.1 hb.1 hn hbv hb' hmv hm (fun x _ h => hcv x h) ?_ ?_)
  · intro x y h
    refine (hev x y h).trans (he y x ?_).symm
    change F (t (s y)) x y
    rw [← show s x = s y from (flux_shift_points ha h).2.2.2.1]
    exact h
  intro y _ h
  obtain ⟨x,hx⟩ := hc' y h
  refine ⟨x,?_⟩
  change F (t (s x)) x y
  rw [show s x = s y from (flux_shift_points ha hx).2.2.2.1]
  exact hx

end RemovableSingularityLean.IntrinsicFlux
