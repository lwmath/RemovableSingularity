/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftWeightedPoint
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftPair
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# The weighted average and terminal estimate for a full turn

§5, second inequality of turn-shift. Use the same
levels and test for the average and terminal error. The size bound
is only used at points in the exterior. The unshifted weighted
integral on the right can therefore also be restricted to the exterior.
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


theorem flux_turn_weighted {U K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hp : proper_in S U) (ho : IsOpen U)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hl : ∃ M, LipschitzOnWith M f S)
    (hc : HasCompactSupport (S.domRestrict f))
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    {h : E3 → ℝ≥0∞} (hh : Measurable h) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hsize : ∀ x ∈ fluxOmega S P d k, h x ≤ C / E (fluxRadius S P d k x)) :
    let s := fluxRadius S P d k
    let F := FluxShiftRel L g B
    let W := fun x => E ‖gapBaseGradient S f x‖
    let c₀ := E (2*π)
    ∀ R ∈ ({F,fun t x y => F t y x} : Set (ℝ → E3 → E3 → Prop)),
      (∫⁻ x in fluxOmega S P d k, (E |f x|)^2 * ((fluxShiftIntegral R s h x / E (s x))^2 +
        (fluxShiftPull R s (fun r => 2*π*r) h x)^2) ∂surfaceMeasure E3) ≤
      2 * (c₀^2 + 1) * ((∫⁻ x in fluxOmega S P d k, (E |f x| * h x)^2 ∂surfaceMeasure E3) +
        C^2 * (c₀^2 * ∫⁻ x in S, (W x)^2 ∂surfaceMeasure E3)) := by
  classical
  intro s F W c₀ R hR
  let Ω := fluxOmega S P d k
  let μ := (surfaceMeasure E3).restrict Ω
  let e := S.piecewise (fun x => |f x|) (fun _ => 0)
  let v := fun x => E (e x) * h x
  have he : Measurable e := hl.choose_spec.continuousOn.abs.measurable_piecewise
    continuousOn_const (measurableSet_gap_surface hs)
  have hv : Measurable v := he.ennreal_ofReal.mul hh
  have heq (x) (hx : x ∈ S) : v x = E |f x| * h x := by
    unfold v e
    rw [piecewise_eq_of_mem _ _ _ hx]
  have hbuf (x) (hx : x ∈ S) (hx' : v x ≠ 0) : closedBall x (2*π*s x + 13/4*d) ⊆ V := by
    apply flux_shift_margin_one hd hsel hf x _ hx
    refine subset_closure ⟨hx,fun hz => hx' ?_⟩
    simp [heq x hx,hz]
  have hve : (∫⁻ x, (v x)^2 ∂μ) = ∫⁻ x, (E |f x| * h x)^2 ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hsel.1 (d := d) (k := k))]
      with x hx
    rw [heq x hx.1]
  obtain ⟨hy,hY,hZ⟩ := flux_shift_second hs hp ho hsel ha hb hv hbuf R hR
  obtain ⟨hf',hg'⟩ := flux_shift_maps hsel ha hb.1
  have hmap : FluxShiftMap R ∧ ∀ t x y, R t x y → y ∈ Ω ∧ s x = s y := by
    rcases hR with rfl | h'
    · exact ⟨hf',fun _ _ _ a => ⟨(flux_shift_points ha a).2.1,(flux_shift_points ha a).2.2.2.1⟩⟩
    rw [mem_singleton_iff.mp h']
    exact ⟨hg',fun _ _ _ a => ⟨(flux_shift_points ha a).1,(flux_shift_points ha a).2.2.2.1.symm⟩⟩
  have hm : AEMeasurable (fluxShiftPull R s (fun r => 2*π*r) v) μ :=
    ((hv.comp hmap.1.2.1).indicator hmap.1.1).comp_aemeasurable
      ((aemeasurable_const.mul (flux_shift_radius_measurable hs hsel.1 d k)).prodMk
        measurable_id.aemeasurable)
  refine flux_shift_pair (a := fun x => E |f x|)
    (X := fun x => fluxShiftIntegral R s h x / E (s x))
    (Z := fluxShiftPull R s (fun r => 2*π*r) h)
    ENNReal.ofReal_ne_top hC hy hm (hY.trans_eq hve) (hZ.trans hve).le
    (flux_turn_gradient hs hp ho hsel ha hb hd hl hc hf R hR) ?_
  intro x
  refine flux_shift_weighted_point hbound hmap.1 hR hv ENNReal.toReal_nonneg ?_
  intro t y hxy
  obtain ⟨hy',hs'⟩ := hmap.2 t x y hxy
  exact ⟨heq y hy'.1,hs'.symm ▸ hsize y hy'⟩

end RemovableSingularityLean.IntrinsicFlux
