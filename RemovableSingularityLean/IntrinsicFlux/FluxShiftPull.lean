/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftOnSupport
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftArea

/-!
# Pulling back a buffered weight by translation

§5. The pullback vanishes when the translation is
unavailable. The initial ball margin pays for the displacement,
leaving enough room to use the exterior area identity.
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

/-- Pull a nonnegative weight along an available shift, using zero elsewhere. -/
@[expose] noncomputable def fluxShiftPull (F : ℝ → E3 → E3 → Prop)
    (s : E3 → ℝ) (t : ℝ → ℝ) (w : E3 → ℝ≥0∞) (x : E3) : ℝ≥0∞ :=
  (fluxShiftDomain F).indicator (w ∘ fluxShiftPoint F) (t (s x),x)

theorem flux_shift_pull {S V : Set E3} {d : ℝ} {μ : Measure E3}
    {F : ℝ → E3 → E3 → Prop} (hm : FluxShiftMap F)
    {s : E3 → ℝ} (hs : AEMeasurable s μ) {t : ℝ → ℝ} (ht : Measurable t)
    {w : E3 → ℝ≥0∞} (hw : Measurable w)
    (hb : ∀ x ∈ S, w x ≠ 0 → closedBall x (t (s x) + 13/4*d) ⊆ V)
    (he : ∀ x y, F (t (s x)) x y → y ∈ S ∧ s x = s y ∧ dist y x ≤ t (s x)) :
    let v := fluxShiftPull F s t w
    AEMeasurable v μ ∧
    (∀ x ∈ S, v x ≠ 0 → closedBall x (13/4*d) ⊆ V) ∧
    (∀ x, v x ≠ 0 → ∃ y, F (t (s x)) x y) ∧
    ∀ x y, F (t (s x)) x y → v x = w y := by
  intro v
  have hc (x) (hx : v x ≠ 0) : ∃ y, F (t (s x)) x y := by
    by_contra hn
    exact hx (indicator_of_notMem (show (t (s x),x) ∉ fluxShiftDomain F from hn) _)
  have heq (x y) (h : F (t (s x)) x y) : v x = w y := by
    obtain ⟨hd,hp⟩ := (hm.2.2.1 _ _ _).mp h
    unfold v fluxShiftPull
    rw [indicator_of_mem hd,Function.comp_apply,hp]
  refine ⟨((hw.comp hm.2.1).indicator hm.1).comp_aemeasurable
    ((ht.comp_aemeasurable hs).prodMk measurable_id.aemeasurable),?_,hc,heq⟩
  intro x _ hx
  obtain ⟨y,hy⟩ := hc x hx
  obtain ⟨hS,hs',hd⟩ := he x y hy
  rw [heq x y hy] at hx
  intro z hz
  apply hb y hS hx
  rw [mem_closedBall,← hs',dist_comm]
  exact (dist_triangle y x z).trans (add_le_add hd ((dist_comm x z).trans_le (mem_closedBall.mp hz)))

end RemovableSingularityLean.IntrinsicFlux
