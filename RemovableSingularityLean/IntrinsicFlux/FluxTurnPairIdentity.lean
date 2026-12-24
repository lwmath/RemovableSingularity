/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPair
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftPairing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# The unshifted and time-averaged angular pairings

§5. The initial density agrees with the signed
surface term. Integrating the velocity at the second point gives
the endpoint difference, evaluated by the covector at the first.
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


theorem flux_turn_pair_identity {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {f : E3 → ℝ} {N v : E3 → E3}
    (hfield : FluxTurnFields S (fluxOmega S P d k) ν (fluxRadius S P d k) f (FluxShiftRel L g B) N v)
    (β : E3 × E3 → Cov) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let Y := fluxShiftPairing F s (fluxTurnPair S f N v β)
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    Y 0 =ᵐ[μ] fluxSurfaceTurn S ν β s f ∧
      ∀ᵐ x ∂μ, (∫ u in Ioc (0:ℝ) 1, Y u x) = fluxTurnEndpoint F ν β s f x := by
  intro F s Y μ
  have hm := (flux_shift_maps hsel ha hb.1).1
  apply eventually_and.mp
  filter_upwards [ae_restrict_mem (measurableSet_fluxOmega hs hsel.1 (d := d) (k := k)),
    hfield.2.2.2.2] with x hx h
  let l := 2*π*s x
  have he (u) : Y u x = f x^2 * β (x,N x) (fluxShiftVector F v x (u*l)) / s x := by
    unfold Y fluxShiftPairing fluxShiftVector
    by_cases ht : (u*l,x) ∈ fluxShiftDomain F
    · rw [indicator_of_mem ht,indicator_of_mem ht,Function.comp_apply,fluxTurnPair,
        indicator_of_mem hx.1]
    rw [indicator_of_notMem ht,indicator_of_notMem ht,map_zero,mul_zero]
  by_cases hn : f x = 0
  · simp [he,fluxSurfaceTurn,fluxTurnEndpoint,hn]
  obtain ⟨_,hxy,hi,hint⟩ := h (subset_closure ⟨hx.1,hn⟩)
  have hx' := (hfield.2.2.1 _ (hfield.2.2.2.1 _ _ _ hxy).1)
  have hx₀ : (0,x) ∈ fluxShiftDomain F := (hfield.2.2.2.1 _ _ _ hxy).1
  have hzero : F 0 x (fluxShiftPoint F (0,x)) := (hm.2.2.1 _ _ _).mpr ⟨hx₀,rfl⟩
  have heq : fluxShiftPoint F (0,x) = x := (dist_le_zero.mp (flux_shift_dist ha hzero)).symm
  constructor
  · rw [he,zero_mul,fluxShiftVector,indicator_of_mem hx₀,Function.comp_apply,heq,hx'.1,hx'.2.1]
    rfl
  simp_rw [he,hx'.1]
  rw [integral_div,integral_const_mul,(β (x,ν x)).integral_comp_comm hi,hint,
    map_smul,smul_eq_mul]
  unfold fluxTurnEndpoint
  have havail : (l,x) ∈ fluxShiftDomain F := ((hm.2.2.1 _ _ _).mp hxy).1
  dsimp only [l]
  rw [indicator_of_mem havail]
  ring

end RemovableSingularityLean.IntrinsicFlux
