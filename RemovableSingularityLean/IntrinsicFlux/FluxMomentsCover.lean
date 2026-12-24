/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCover
public import RemovableSingularityLean.IntrinsicFlux.FluxCellTurn
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.MassDistances

/-!
# Localizing the divergence moments outside the cores

§5. It is enough to cover the points of the
surface outside the cores where the test does not vanish. This does
not require any lower bound for the radius on other components.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory Metric

theorem measurableSet_fluxOmega {S P : Set E3} {d k : ℝ} (hs : embedded_surface S)
    (hP : P.Finite) : MeasurableSet (fluxOmega S P d k) := by
  let B := fun p => {x : S | E (k * R S d p / 20) < D S p x}
  have hb (p) : MeasurableSet (B p) := measurableSet_lt measurable_const
    (continuousOn_iff_continuous_domRestrict.mp (mass_distance_continuous hs p)).measurable
  have he : fluxOmega S P d k = ((↑) : S → E3) '' (⋂ p ∈ P, B p) := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,mem_iInter₂.mpr h,rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact ⟨y.property,mem_iInter₂.mp h⟩
  rw [he]
  exact (measurableSet_gap_surface hs).subtype_image
    (MeasurableSet.biInter hP.countable fun p _ => hb p)

theorem flux_moments_cover {S P V : Set E3} {d k : ℝ} {A : E3 → Q → E3 × E3} {f : E3 → ℝ}
    (hs : embedded_surface S) (hP : P.Finite) (hd : 0 < d) (hk : 0 < k)
    (hb : ∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧ fluxRadius S P d k x < 2*d)
    (ha : ∀ p ∈ fluxContributing S P V d k, ∀ y, y ≠ p →
      fluxEnvelope S P d k y = fluxCost S d k p y → fluxEnvelope S P d k y < ⊤ →
      fluxRadius S P d k y < 2*d →
      ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A p (T,φ)).1 = y ∧ D S p y = E T)
    (hm : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let W := fluxMoments S (fluxRadius S P d k) f
    let M := fun p => (fun q => (A p q).1) '' fluxParams S P d k p (A p)
    (∫⁻ y in fluxOmega S P d k, W y ∂surfaceMeasure E3) ≤
      ∫⁻ y in ⋃ p ∈ fluxContributing S P V d k, M p, W y ∂surfaceMeasure E3 := by
  intro W M
  have hc : Function.support ((fluxOmega S P d k).indicator W) ⊆
      ⋃ p ∈ fluxContributing S P V d k, M p := by
    intro x h
    have hx : x ∈ fluxOmega S P d k := by
      by_contra hn
      exact h (Set.indicator_of_notMem hn _)
    refine flux_cover hP hd hk hb ha hx (hm x hx.1 ?_)
    intro hz
    exact h (by simp [Set.indicator_of_mem hx,W,fluxMoments,hz])
  rw [← lintegral_indicator (measurableSet_fluxOmega hs hP),← setLIntegral_eq_of_support_subset hc]
  exact lintegral_mono (indicator_le_self _ _)

end RemovableSingularityLean.IntrinsicFlux
