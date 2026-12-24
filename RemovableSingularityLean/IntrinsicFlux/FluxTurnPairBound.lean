/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnPair
public import RemovableSingularityLean.IntrinsicFlux.FluxPairingChange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform domination of the forward pairing

§5. The size of the normal derivative is evaluated
at the destination. The translated position still belongs to the
working region when the numerator is nonzero.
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


theorem flux_turn_pair_bound {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    {f : E3 → ℝ} {N v : E3 → E3}
    (hfield : FluxTurnFields S (fluxOmega S P d k) ν (fluxRadius S P d k) f (FluxShiftRel L g B) N v)
    (hd : 0 < d) (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    {β : E3 × E3 → Cov} {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ M) :
    let F := FluxShiftRel L g B
    let s := fluxRadius S P d k
    let Y := fluxShiftPairing F s (fluxTurnPair S f N v β)
    ∀ x ∈ S, ∀ u ∈ Icc (0:ℝ) 1, E |Y u x| ≤ E (8*M) * E ((f x / s x)^2) := by
  intro F s Y x hx u hu
  by_cases hn : f x = 0
  · have he : Y u x = 0 := by
      by_cases ha' : (u*(2*π*s x),x) ∈ fluxShiftDomain F <;>
        simp [Y,fluxShiftPairing,ha',fluxTurnPair,hx,hn]
    simp [he]
  let t := u*(2*π*s x)
  by_cases ht : (t,x) ∈ fluxShiftDomain F
  case neg =>
    have he : Y u x = 0 := by
      unfold Y fluxShiftPairing
      rw [indicator_of_notMem ht,zero_div]
    simp [he]
  let y := fluxShiftPoint F (t,x)
  have hxy : F t x y := ((flux_shift_maps hsel ha hb.1).1.2.2.1 _ _ _).mpr ⟨ht,rfl⟩
  obtain ⟨hx',hy'⟩ := hfield.2.2.2.1 t x y hxy
  obtain ⟨he,_,hS,_⟩ := hfield.2.2.1 x hx'
  obtain ⟨_,_,hS',hv⟩ := hfield.2.2.1 y hy'
  have hνx : N x ∈ sphere (0 : E3) 1 := by
    rw [he]
    exact mem_sphere_zero_iff_norm.mpr (((hν _ hS).2.self_of_nhdsWithin hx).1)
  have hlen : t ≤ 2*π*s x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hu.2
  have hyV : y ∈ V := flux_shift_margin_one hd hsel hf x (subset_closure ⟨hx,hn⟩) hx
    (mem_closedBall.mpr ((dist_comm y x).trans_le ((flux_shift_dist ha hxy).trans
      (hlen.trans (le_add_of_nonneg_right (by positivity))))))
  obtain ⟨hp,hA⟩ := (flux_turn_curvature hs hsel).2.1 y ⟨hS'.1,hyV⟩
  have hs' : s x = s y := (flux_shift_points ha hxy).2.2.2.1
  have hpos : 0 < s x := hs'.trans_gt hp
  have hcurv : ‖v y‖ ≤ 8 / s x := by
    rw [hs']
    exact (hv.trans (le_add_of_nonneg_left zero_le_one)).trans
      ((le_div_iff₀ hp).mpr (by rwa [mul_comm]))
  have hβ : |β (x,N x) (v y)| ≤ M * (8 / s x) := by
    rw [← Real.norm_eq_abs]
    exact ((β (x,N x)).le_opNorm _).trans
      (mul_le_mul (hval _ ⟨hS.2,hνx⟩) hcurv (norm_nonneg _) hM)
  have hY : Y u x = f x^2 * β (x,N x) (v y) / s x := by
    unfold Y fluxShiftPairing
    rw [indicator_of_mem ht,fluxTurnPair,indicator_of_mem hx]
  rw [hY,abs_div,abs_of_pos hpos,abs_mul,abs_of_nonneg (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8*M)]
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hβ (sq_nonneg _)) hpos.le).trans_eq ?_
  ring

end RemovableSingularityLean.IntrinsicFlux
