/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalTurn
public import RemovableSingularityLean.IntrinsicFlux.FluxSurfacePull
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

/-!
# The two positions in the angular pairing

§5. The two measured fields have the properties
of the full turn proved earlier. The pairing takes the test and
covector at the first point and the normal velocity at the second.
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

/-- The measured fields of the full turn, including the endpoint formula. -/
@[expose] def FluxTurnFields (S Ω : Set E3) (ν : E3 → E3) (s f : E3 → ℝ)
    (F : ℝ → E3 → E3 → Prop) (N v : E3 → E3) : Prop :=
    let l := fun x => 2*π*s x
    Measurable N ∧ Measurable v ∧
      (∀ x, (0,x) ∈ fluxShiftDomain F → N x = ν x ∧ v x = fluxNormalSpeed S ν s x ∧
        x ∈ S ∩ closedBall (0 : E3) (1/2) ∧ ‖v x‖ ≤ gapBaseCurvature S x) ∧
      (∀ t x y, F t x y → (0,x) ∈ fluxShiftDomain F ∧ (0,y) ∈ fluxShiftDomain F) ∧
      ∀ᵐ x ∂(surfaceMeasure E3).restrict Ω,
        x ∈ closure {y ∈ S | f y ≠ 0} →
        let y := fluxShiftPoint F (l x,x)
        0 < l x ∧ F (l x) x y ∧
          IntegrableOn (fun u => fluxShiftVector F v x (u*l x)) (Ioc 0 1) ∧
          (∫ u in Ioc (0:ℝ) 1, fluxShiftVector F v x (u*l x)) = (l x)⁻¹ • (ν y - ν x)

/-- The two-position numerator, extended by zero off the test surface. -/
@[expose] noncomputable def fluxTurnPair (S : Set E3) (f : E3 → ℝ) (N v : E3 → E3)
    (β : E3 × E3 → Cov) (x y : E3) : ℝ :=
  (S.indicator f x)^2 * β (x,N x) (v y)

/-- The endpoint term after division by the turn length and the radius, zero on unavailable arcs. -/
@[expose] noncomputable def fluxTurnEndpoint (F : ℝ → E3 → E3 → Prop) (ν : E3 → E3)
    (β : E3 × E3 → Cov) (s f : E3 → ℝ) (x : E3) : ℝ :=
  let l := 2*π*s x
  f x^2 / (s x * l) * (fluxShiftDomain F).indicator
    (fun z => β (x,ν x) (ν (fluxShiftPoint F z) - ν x)) (l,x)

theorem flux_turn_pair_measurable {S : Set E3} {f : E3 → ℝ} {N v : E3 → E3}
    {β : E3 × E3 → Cov} (hs : embedded_surface S) (hf : ContinuousOn f S)
    (hn : Measurable N) (hv : Measurable v) (hc : Continuous β) :
    Measurable (Function.uncurry (fluxTurnPair S f N v β)) := by
  classical
  have hm : Measurable (S.indicator f) :=
    hf.measurable_piecewise continuousOn_const (measurableSet_gap_surface hs)
  have he : Measurable (fun x => β (x,N x)) :=
    hc.measurable.comp (measurable_id.prodMk hn)
  have happ : Continuous (fun z : Cov × E3 => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  exact ((hm.comp measurable_fst).pow_const 2).mul
    (happ.measurable.comp ((he.comp measurable_fst).prodMk (hv.comp measurable_snd)))

end RemovableSingularityLean.IntrinsicFlux
