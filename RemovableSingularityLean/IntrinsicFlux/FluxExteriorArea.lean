/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
public import RemovableSingularityLean.IntrinsicFlux.FluxImageExterior
public import RemovableSingularityLean.IntrinsicFlux.FluxImageSum
public import RemovableSingularityLean.IntrinsicFlux.FluxMomentsCover
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Exterior area as a sum over the actual fans

§5. Every shifted minimizing image
lies in the exterior of the closed cores. They cover the buffered
support of the test and are pairwise disjoint up to area zero.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

open scoped Function

theorem flux_exterior_area {S P U V : Set E3} {d k : ℝ} {A : E3 → Q → E3 × E3} {δ : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hPS : P ⊆ S)
    (hP : P.Finite) (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hb : ∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧ fluxRadius S P d k x < 2*d) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let J := fun p => fluxParams S P d k p (A p)
    let X := fun p q => (A p q).1
    let M := fun p => X p '' J p
    (∀ p ∈ Z, 0 < δ p) → (∀ p ∈ Z, MassFlowOn S (A p) (Ioo (-δ p) (2*d))) →
    (∀ p ∈ Z, ∀ θ, X p (0,θ) = p) →
    (∀ p ∈ Z, ∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxEnvelope S P d k y < ⊤ → s y < 2*d →
      ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, X p (T,φ) = y ∧ D S p y = E T) →
    (∀ p ∈ Z, let l := k * R S d p / 20
      ∀ θ ∈ Ioc (-π) π, ∃ T, T < 2*d ∧
        (∀ t ∈ Ico 0 (2*d), s (X p (t,θ)) = l + t ↔ t ≤ T) ∧
        X p (T,θ) ∈ fluxInterface S s ∧
        ∀ t ∈ Ioo 0 T, X p (t,θ) ∉ fluxInterface S s) →
    (∀ p ∈ Z, AEMeasurable (fluxError S s) ((μ).restrict (M p)) ∧
      ∀ w : E3 → ℝ≥0∞, (∫⁻ y in M p, w y ∂μ) =
        E svAreaFactor * ∫⁻ q in J p, w (X p q) * E (fluxPolarDensity (A p) q)) →
    AEMeasurable (fluxError S s) ((μ).restrict (⋃ p ∈ Z, M p)) ∧
    ∀ w : E3 → ℝ≥0∞, (∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V) →
      (∫⁻ y in fluxOmega S P d k, w y ∂μ) =
        E svAreaFactor * ∑' p : Z, ∫⁻ q in J p, w (X p q) * E (fluxPolarDensity (A p) q) := by
  intro Z s J X M hδ hA h0 hcov hfan harea
  have hZ : Z ⊆ P := fun _ h => h.1
  have hfin := hP.subset hZ
  let _ : Countable Z := hfin.countable.to_subtype
  have hm (p) (h : p ∈ Z) : MeasurableSet (M p) :=
    (flux_image_null hs hPS (hZ h) hd hk (hδ p h) (hA p h) (h0 p h)).1
  have hsub : (⋃ p ∈ Z, M p) ⊆ fluxOmega S P d k :=
    iUnion₂_subset fun p h => flux_image_exterior hs hPS (hZ h) hd hk hsep
      (hδ p h) (hA p h) (h0 p h)
  have hi := flux_images_disjoint (A := A) hs hp ho hPS hd hk hsep hZ hδ hA h0 hfan
  constructor
  · rw [← iUnion_subtype (fun p => p ∈ Z) (fun p => M p)]
    exact aemeasurable_iUnion_iff.mpr fun p => (harea _ p.property).1
  intro w hw
  have he : (∫⁻ y in fluxOmega S P d k, w y ∂μ) = ∫⁻ y in ⋃ p ∈ Z, M p, w y ∂μ := by
    refine le_antisymm ?_ (lintegral_mono_set hsub)
    have hc : Function.support ((fluxOmega S P d k).indicator w) ⊆ ⋃ p ∈ Z, M p := by
      intro x hx
      have h : x ∈ fluxOmega S P d k := by
        by_contra hn
        exact hx (indicator_of_notMem hn _)
      exact flux_cover (A := A) hP hd hk hb hcov h
        (hw x h.1 (fun hz => hx (by rw [indicator_of_mem h,hz])))
    rw [← lintegral_indicator (measurableSet_fluxOmega hs hP),← setLIntegral_eq_of_support_subset hc]
    exact lintegral_mono (indicator_le_self _ _)
  rw [he,lintegral_biUnion₀ hfin.countable (fun p h => (hm p h).nullMeasurableSet) hi,
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => (harea _ p.property).2 w


end RemovableSingularityLean.IntrinsicFlux
