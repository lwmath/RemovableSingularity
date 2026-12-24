/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftPairing
import Mathlib.Tactic.Positivity

/-!
# Exchanging the arguments of a signed pairing

§5. For each normalized time, move the first
argument back by the same arclength. The initial ball margin
makes the change of variables valid for either signed density.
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


theorem flux_pairing_change {K : Set E3} {H : ℝ} (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B)
    {Φ : E3 → E3 → ℝ} (hΦ : Measurable (Function.uncurry Φ)) {u : ℝ}
    (hu : u ∈ Ioc (0:ℝ) 1) :
    let F := FluxShiftRel L g B
    let G := fun t x y => F t y x
    let s := fluxRadius S P d k
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let Y := fluxShiftPairing F s Φ u
    let Z := fluxShiftPairing G s (fun y x => Φ x y) u
    (∀ x ∈ S, ∀ y, Φ x y ≠ 0 → closedBall x (2*π*s x + 13/4*d) ⊆ V) →
    Integrable Y μ → Integrable Z μ ∧ (∫ x, Y x ∂μ) = ∫ y, Z y ∂μ := by
  intro F G s μ Y Z hbuf hi
  obtain ⟨hf,hg⟩ := flux_shift_maps hsel ha hb
  have hr := flux_shift_radius_measurable hs hsel.1 d k
  obtain ⟨_,_,hY,he⟩ := flux_shift_pairing hf hr hΦ
  have hm : Measurable (Function.uncurry (fun y x => Φ x y)) := hΦ.comp measurable_swap
  obtain ⟨hZ,_,hz,he'⟩ := flux_shift_pairing hg hr hm
  let t := fun r => u*(2*π*r)
  have ht (r) (h : 0 ≤ r) : 0 ≤ t r := mul_nonneg hu.1.le (by positivity)
  have hh (x) : t (s x) ≤ 2*π*s x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hu.2
  have heq (x y) (h : F (t (s y)) x y) : F (t (s x)) x y := by
    rw [show s x = s y from (flux_shift_points ha h).2.2.2.1]
    exact h
  refine flux_shift_signed ha hsel.1 hb ht ?_ ?_ hi (hZ u) ?_ ?_ ?_
  · intro x hx h
    obtain ⟨y,_,hne⟩ := hY u x h
    exact (closedBall_subset_closedBall (le_add_of_nonneg_left
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg))).trans (hbuf x hx y hne)
  · intro y _ h
    obtain ⟨x,hx,hne⟩ := hz u y h
    have hxy := heq x y hx
    intro z hzy
    apply hbuf x (flux_shift_points ha hxy).1.1 y hne
    rw [mem_closedBall,dist_comm]
    exact (dist_triangle x y z).trans (add_le_add ((flux_shift_dist ha hxy).trans (hh x))
      ((dist_comm y z).trans_le (mem_closedBall.mp hzy)))
  · intro x _ h
    obtain ⟨y,hxy,_⟩ := hY u x h
    exact ⟨y,hxy⟩
  · intro x y h
    have hs' : s x = s y := (flux_shift_points ha h).2.2.2.1
    have h' : G (t (s y)) y x := by rw [← hs']; exact h
    exact (he u x y h).trans ((congrArg (fun r => Φ x y / r) hs').trans (he' u y x h').symm)
  intro y _ h
  obtain ⟨x,hx,_⟩ := hz u y h
  exact ⟨x,heq x y hx⟩

end RemovableSingularityLean.IntrinsicFlux
