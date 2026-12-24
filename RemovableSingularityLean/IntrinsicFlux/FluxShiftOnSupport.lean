/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenAE

/-!
# Both shifts are available almost everywhere near the test

§5. This is a surface-measure statement for every
measurable displacement depending only on the radius. The weight
can be merely almost everywhere measurable on the exterior.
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

theorem flux_shift_on_support {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {t : ℝ → ℝ} (ht : Measurable t) (hn : ∀ r, 0 ≤ r → 0 ≤ t r)
    {w : E3 → ℝ≥0∞}
    (hw : AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k))) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    (∀ x ∈ S, w x ≠ 0 → closedBall x (t (s x) + 13/4*d) ⊆ V) →
    ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k), w x ≠ 0 →
      (∃ y, F (t (s x)) x y) ∧ (∃ y, F (t (s x)) y x) := by
  intro s F hbuf
  let Z := fluxContributing S P V d k
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  let D₀ := fluxShiftDomain F ∩ fluxShiftDomain (fun t x y => F t y x)
  obtain ⟨hf,hg⟩ := flux_shift_maps hsel ha hb.1
  have hm : MeasurableSet D₀ := hf.1.inter hg.1
  let U := fun z : (ℝ × E3) × ℝ≥0∞ =>
    (Prod.fst ⁻¹' D₀ᶜ).indicator Prod.snd z
  let W := fun x => U ((t (s x),x),w x)
  have he (x) : W x ≠ 0 ↔ (t (s x),x) ∉ D₀ ∧ w x ≠ 0 := by
    by_cases h : (t (s x),x) ∈ D₀ <;> simp [W,U,Set.indicator,h]
  have hW : AEMeasurable W ((surfaceMeasure E3).restrict (fluxOmega S P d k)) :=
    (measurable_snd.indicator (hm.compl.preimage measurable_fst)).comp_aemeasurable
      (((ht.comp_aemeasurable (flux_shift_radius_measurable hs hsel.1 d k)).prodMk
        measurable_id.aemeasurable).prodMk hw)
  have hzero : ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k), W x = 0 := by
    refine flux_open_ae_zero ha ?_ hW ?_
    · intro x hx h
      exact (closedBall_subset_closedBall (le_add_of_nonneg_left (hn _ ENNReal.toReal_nonneg))).trans
        (hbuf x hx ((he x).mp h).2)
    filter_upwards [hb.1.2.1] with r hr
    intro i
    filter_upwards [(flux_shift_off_ends (fun j => L j r) i).2 (t r)] with u hu
    intro hx
    by_contra h
    obtain ⟨hmiss,hne⟩ := (he _).mp h
    obtain ⟨_,_,hΩ,hs',_⟩ := (((ha.2 i.1).2 r).2.2.1 i.2).2.2 u hx
    have hr' : s (g i (r,u)) = r := hs'
    have hm' := hbuf _ hΩ.1 hne
    change closedBall (g i (r,u)) (t (s (g i (r,u))) + 13/4*d) ⊆ V at hm'
    rw [hr'] at hm' hmiss
    exact hmiss (hb.2 r hr i u hx (t r) (hn _ (ENNReal.toReal_nonneg.trans_eq hr')) hm' hu)
  filter_upwards [hzero] with x hx h
  by_contra hn'
  exact (he x).mpr ⟨hn',h⟩ hx

end RemovableSingularityLean.IntrinsicFlux
