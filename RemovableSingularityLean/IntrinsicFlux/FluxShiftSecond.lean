/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftMean
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftSigma
import Mathlib.Tactic.Positivity

/-!
# Second moments under both translations

§5. The weight only needs one turn of clearance
in addition to the margin used for the exterior area formula.
The same level set and the same normalization serve both directions.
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


theorem flux_shift_second {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {w : E3 → ℝ≥0∞} (hw : Measurable w) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    (∀ x ∈ S, w x ≠ 0 → closedBall x (2*π*s x + 13/4*d) ⊆ V) →
    ∀ R ∈ ({F,fun t x y => F t y x} : Set (ℝ → E3 → E3 → Prop)),
      AEMeasurable (fluxShiftMean R s w) μ ∧
      (∫⁻ x, (fluxShiftMean R s w x)^2 ∂μ) ≤ (∫⁻ x, (w x)^2 ∂μ) ∧
      (∫⁻ x, (fluxShiftPull R s (fun r => 2*π*r) w x)^2 ∂μ) = ∫⁻ x, (w x)^2 ∂μ := by
  intro s F μ hbuf R hR
  have : SigmaFinite μ := flux_shift_sigma hs hp ho d k
  obtain ⟨hf,hg⟩ := flux_shift_maps hsel ha hb.1
  have hm : FluxShiftMap R := by
    rcases hR with rfl | h
    · exact hf
    rw [mem_singleton_iff.mp h]
    exact hg
  refine flux_shift_mean hm (flux_shift_radius_measurable hs hsel.1 d k) hw ?_
  intro u hu
  let t := fun r => u * (2*π*r)
  have ht : Measurable t := measurable_const.mul (measurable_const.mul measurable_id)
  have hn : ∀ r, 0 ≤ r → 0 ≤ t r := fun r hr => mul_nonneg hu.1.le (by positivity)
  have hbw (x) (hx : x ∈ S) (hw' : w x ^ 2 ≠ 0) :
      closedBall x (t (s x) + 13/4*d) ⊆ V := by
    refine Subset.trans (closedBall_subset_closedBall (add_le_add_left ?_ _))
      (hbuf x hx (fun h => hw' (by simp [h])))
    have hs' : 0 ≤ s x := ENNReal.toReal_nonneg
    exact mul_le_of_le_one_left (by positivity) hu.2
  obtain ⟨he,he'⟩ := flux_shift_transport hs hsel ha hb ht hn (hw.pow_const 2) hbw
  rcases hR with rfl | h
  · exact he
  rw [mem_singleton_iff.mp h]
  exact he'

end RemovableSingularityLean.IntrinsicFlux
