/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalShift
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDefect
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Normal displacement along a turn

§5. On every available shift, integrate the normal velocity
and bound its norm by the curvature at the shifted point. For one
full turn the continuous part of the defect controls this integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric MeasureTheory Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ENNReal Real

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ

variable {S V K P : Set E3} {d k H : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    {B : Set ℝ} {x y : E3}

theorem flux_turn_normal_measurable (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (hb : FluxShiftLevels L g B) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    Measurable (fun z : ℝ × E3 =>
      fluxShiftPull F s (fun _ => z.1) (fun w => E (gapBaseCurvature S w)) z.2) := by
  classical
  intro F s
  have hm : FluxShiftMap F := (flux_shift_maps hsel ha hb).1
  let w := S.piecewise (gapBaseCurvature S) (fun _ => 0)
  have hw : Measurable w := (continuousOn_gapBaseCurvature hs).measurable_piecewise
    continuousOn_const (measurableSet_gap_surface hs)
  have he : (fluxShiftDomain F).indicator ((fun z => E (gapBaseCurvature S z)) ∘ fluxShiftPoint F) =
      (fluxShiftDomain F).indicator ((fun z => E (w z)) ∘ fluxShiftPoint F) := by
    apply indicator_congr
    intro z hz
    have hy : F z.1 z.2 (fluxShiftPoint F z) := (hm.2.2.1 _ _ _).mpr ⟨hz,rfl⟩
    exact congrArg E (piecewise_eq_of_mem _ _ _ (flux_shift_points ha hy).2.1.1).symm
  change Measurable ((fluxShiftDomain F).indicator ((fun z => E (gapBaseCurvature S z)) ∘
    fluxShiftPoint F))
  rw [he]
  exact ((hw.ennreal_ofReal.comp hm.2.1).indicator hm.1)

theorem flux_turn_normal_distance (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (hb : FluxShiftLevels L g B)
    {t : ℝ} (hxy : FluxShiftRel L g B t x y) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    E ‖ν y - ν x‖ ≤ ∫⁻ u in Ioc 0 t,
      fluxShiftPull F s (fun _ => u) (fun w => E (gapBaseCurvature S w)) x := by
  intro F s
  obtain ⟨N,v,_,_,he,hi⟩ := flux_normal_shift hs hd' hK hν hsel ha hb
  obtain ⟨hx,hy,_,hint⟩ := hi t x y hxy
  rw [← (he x hx).1,← (he y hy).1,← hint]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)).trans
    (ENNReal.ofReal_toReal_le.trans (lintegral_mono ?_))
  intro u
  by_cases hu : (u,x) ∈ fluxShiftDomain F
  · have hm : FluxShiftMap F := (flux_shift_maps hsel ha hb).1
    have h : F u x (fluxShiftPoint F (u,x)) := (hm.2.2.1 _ _ _).mpr ⟨hu,rfl⟩
    unfold F at hu
    simp only [fluxShiftVector,fluxShiftPull,F,indicator_of_mem hu,Function.comp_apply]
    exact ENNReal.ofReal_le_ofReal (he _ (hi _ _ _ h).2.1).2.2.2
  unfold F at hu
  simp [fluxShiftVector,fluxShiftPull,F,hu]

theorem flux_turn_normal_full (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (hb : FluxShiftLevels L g B)
    (hxy : FluxShiftRel L g B (2*π*fluxRadius S P d k x) x y) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    E ‖ν y - ν x‖ ≤ fluxShiftIntegral F s (fluxTurnRate S s) x := by
  intro F s
  refine (flux_turn_normal_distance hs hd' hK hν hsel ha hb hxy).trans (lintegral_mono ?_)
  intro u
  dsimp only [fluxShiftPull,F]
  by_cases hu : (u,x) ∈ fluxShiftDomain (FluxShiftRel L g B)
  · rw [indicator_of_mem hu,indicator_of_mem hu]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg _))
  rw [indicator_of_notMem hu,indicator_of_notMem hu]

theorem flux_turn_normal_defect (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) (hb : FluxShiftLevels L g B)
    (hxy : FluxShiftRel L g B (2*π*fluxRadius S P d k x) x y) {J : E3 → ℝ≥0∞}
    (hD : fluxTurnDefect S (fluxRadius S P d k) (FluxShiftRel L g B) J x < 1) :
    ‖ν y - ν x‖ ≤ (fluxTurnDefect S (fluxRadius S P d k) (FluxShiftRel L g B) J x).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal (hD.trans ENNReal.one_lt_top).ne]
  refine (flux_turn_normal_full hs hd' hK hν hsel ha hb hxy).trans ?_
  unfold fluxTurnDefect at hD ⊢
  have h := (min_lt_iff.mp hD).resolve_left (lt_irrefl _)
  rw [min_eq_right h.le]
  exact le_add_right le_rfl

end RemovableSingularityLean.IntrinsicFlux
