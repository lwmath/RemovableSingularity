/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalShift
public import RemovableSingularityLean.IntrinsicFlux.FluxCurvatureShift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity

/-!
# The averaged normal velocity at a full turn

§5. Choose measurable representatives valid for all
available shifts. A full forward turn exists at almost every initial
point in the support. Its average velocity is the actual endpoint
increment divided by the turn length.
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


theorem flux_normal_turn {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ}
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let l := fun x => 2*π*s x
    ∃ N v : E3 → E3, Measurable N ∧ Measurable v ∧
      (∀ x, (0,x) ∈ fluxShiftDomain F → N x = ν x ∧ v x = fluxNormalSpeed S ν s x ∧
        x ∈ S ∩ closedBall (0 : E3) (1/2) ∧ ‖v x‖ ≤ gapBaseCurvature S x) ∧
      (∀ t x y, F t x y → (0,x) ∈ fluxShiftDomain F ∧ (0,y) ∈ fluxShiftDomain F) ∧
      ∀ᵐ x ∂(surfaceMeasure E3).restrict (fluxOmega S P d k),
        x ∈ closure {y ∈ S | f y ≠ 0} →
        let y := fluxShiftPoint F (l x,x)
        0 < l x ∧ F (l x) x y ∧
          IntegrableOn (fun u => fluxShiftVector F v x (u*l x)) (Ioc 0 1) ∧
          (∫ u in Ioc (0:ℝ) 1, fluxShiftVector F v x (u*l x)) = (l x)⁻¹ • (ν y - ν x) := by
  intro F s l
  obtain ⟨N,v,hN,hv,he,hi⟩ := flux_normal_shift hs hd' hK hν hsel ha hb.1
  refine ⟨N,v,hN,hv,he,fun t x y h => ⟨(hi t x y h).1,(hi t x y h).2.1⟩,?_⟩
  let J := closure {y ∈ S | f y ≠ 0}
  let w := J.indicator (fun _ => (1 : ℝ≥0∞))
  have hw : Measurable w := measurable_const.indicator isClosed_closure.measurableSet
  have hh (x) (hx : x ∈ S) (hx' : w x ≠ 0) : closedBall x (l x + 13/4*d) ⊆ V := by
    refine flux_shift_margin_one hd hsel hf x ?_ hx
    by_contra hn
    exact hx' (indicator_of_notMem hn _)
  have hc := flux_shift_on_support hs hsel ha hb (t := fun r => 2*π*r)
    (measurable_const.mul measurable_id) (fun r hr => by positivity) hw.aemeasurable hh
  filter_upwards [hc,ae_restrict_mem (measurableSet_fluxOmega hs hsel.1 (d := d) (k := k))]
    with x hx hΩ hJ
  intro y
  have hne : w x ≠ 0 := by rw [show w x = 1 from indicator_of_mem hJ _]; exact one_ne_zero
  have hV : x ∈ V := hh x hΩ.1 hne (mem_closedBall_self
    (add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (by positivity)))
  have hp : 0 < l x := mul_pos (by positivity)
    ((flux_turn_curvature hs hsel).2.1 x ⟨hΩ.1,hV⟩).1
  have hxy : F (l x) x y :=
    ((flux_shift_maps hsel ha hb.1).1.2.2.1 _ _ _).mpr ⟨(hx hne).1,rfl⟩
  obtain ⟨hx',hy',hint,heq⟩ := hi _ _ _ hxy
  refine ⟨hp,hxy,?_,?_⟩
  · have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr hint
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    simpa only [zero_div,div_self hp.ne'] using h.comp_mul_right (c := l x)
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_mul_right _ hp.ne',
    zero_mul,one_mul,intervalIntegral.integral_of_le hp.le,heq,(he x hx').1,(he y hy').1]

end RemovableSingularityLean.IntrinsicFlux
