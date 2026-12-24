/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCovectorBack
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftDifference
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftYoung
public import RemovableSingularityLean.IntrinsicFlux.FluxCurvatureShift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Pointwise error in the backward translation of the angular covector

§5. The bound is uniform in the displacement.
The term quadratic in the gradient integral uses the curvature
radius at the destination. The other products are separated into
the unshifted energy and the two moments of the preceding estimate.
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

/-- The three nonnegative majorants after dividing by the shifted radius. -/
@[expose] noncomputable def fluxBackwardError (G : ℝ → E3 → E3 → Prop) (S : Set E3)
    (s f : E3 → ℝ) (M L : ℝ) (y : E3) : ℝ≥0∞ :=
  let D₀ := fluxShiftIntegral G s (fun x => E ‖gapBaseGradient S f x‖) y
  let J := fluxShiftIntegral G s (fun x => E (1 + gapBaseCurvature S x)) y
  (E M + E L) * fluxEnergy S f y + (9 * E M) * (D₀ / E (s y))^2 +
    E L * (E |f y| * (J / E (s y)))^2

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}


theorem flux_backward_error {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0 : E3) (1/4))
    (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {β : E3 × E3 → Cov} {L₀ : ℝ} (hL : 0 ≤ L₀) (hβ : ContDiff ℝ ∞ β)
    (hD : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖D β p‖ ≤ L₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hval : ∀ p ∈ closedBall (0 : E3) (1/2) ×ˢ sphere (0 : E3) 1, ‖β p‖ ≤ M)
    {B : Set ℝ} (hb : FluxShiftAvailable V d L g B)
    (hd : 0 < d) {f : E3 → ℝ} (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V)
    (hbound : ∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r)
    {t : ℝ} {x y : E3} (h : FluxShiftRel L g B t x y)
    (ht : t ≤ 2*π*fluxRadius S P d k y) {z : E3} (hz : ‖z‖ ≤ gapBaseCurvature S y) :
    let G := fun t x y => FluxShiftRel L g B t y x
    let s := fluxRadius S P d k
    E |f y^2 * β (y,ν y) z / s y - f x^2 * β (x,ν x) z / s y| ≤
      fluxBackwardError G S s f M L₀ y := by
  intro G s
  obtain ⟨hx,hy,_,he,_⟩ := flux_shift_points ha h
  by_cases hv : y ∈ V
  case neg =>
    have hfy : f y = 0 := by
      by_contra hn
      exact hv (hf y hy.1 hn (mem_closedBall_self (by positivity)))
    have hfx : f x = 0 := by
      by_contra hn
      have hh := flux_shift_margin_one hd hsel hf x (subset_closure ⟨hx.1,hn⟩) hx.1
      rw [he] at hh
      exact hv (hh (mem_closedBall.mpr ((dist_comm y x).trans_le
        ((flux_shift_dist ha h).trans (ht.trans (le_add_of_nonneg_right (by positivity)))))))
    simp [hfy,hfx]
  have hx' : x ∈ S ∩ closedBall (0 : E3) (1/2) := by
    obtain ⟨_,r,_,p,i,j,u,v,hp,rfl,_⟩ := h
    have hu := hp.2.2.2.2.1
    exact flux_arc_half hs hd' hK hν hsel ha r i (hu.1.trans hu.2) u (Ioo_subset_Icc_self hu)
  have heval : E |β (x,ν x) z| ≤ E M * E (gapBaseCurvature S y) := by
    have hn : ν x ∈ sphere (0 : E3) 1 :=
      mem_sphere_zero_iff_norm.mpr (((hν _ hx').2.self_of_nhdsWithin hx'.1).1)
    rw [← Real.norm_eq_abs,← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (((β (x,ν x)).le_opNorm z).trans
      (mul_le_mul (hval _ ⟨hx'.2,hn⟩) hz (norm_nonneg _) hM))
  have hβ' := flux_covector_back hs hd' hK hν hsel ha hL hβ hD hb.1 h ht z
  rw [ENNReal.ofReal_mul hL] at hβ'
  have hδ := hβ'.trans (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hz) _) _)
  have hdif := flux_shift_variation hbound (flux_shift_maps hsel ha hb.1).2
    (Or.inr (mem_singleton _)) ht h
  rw [abs_sub_comm] at hdif
  obtain ⟨hs',hA⟩ := (flux_turn_curvature hs hsel).2.1 y ⟨hy.1,hv⟩
  have hc : E (s y) * E (gapBaseCurvature S y) ≤ 8 := by
    rw [← ENNReal.ofReal_mul hs'.le,← show E 8 = 8 by norm_num]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hs'.le).trans hA)
  have hen : (E |f y| * E (gapBaseCurvature S y))^2 ≤ fluxEnergy S f y := by
    rw [mul_pow,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
      ← ENNReal.ofReal_pow ((norm_nonneg _).trans hz),
      ← ENNReal.ofReal_mul (sq_nonneg _),fluxEnergy]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [sq_nonneg (f y),sq_nonneg ‖gapBaseGradient S f y‖]
  rw [← sub_div,abs_div,abs_of_pos (show 0 < s y from hs'),ENNReal.ofReal_div_of_pos hs']
  refine (ENNReal.div_le_div_right (flux_shift_difference hdif heval hδ) _).trans ?_
  refine (flux_shift_young (ENNReal.ofReal_pos.mpr hs').ne' ENNReal.ofReal_ne_top hc).trans ?_
  exact add_le_add (add_le_add (mul_le_mul_right hen _) le_rfl) le_rfl

end RemovableSingularityLean.IntrinsicFlux
