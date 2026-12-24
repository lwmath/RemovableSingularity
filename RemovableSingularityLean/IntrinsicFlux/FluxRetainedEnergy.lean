/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRetained
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy on the doubled cores and its support

§5. Charge the discarded doubled cores to the
zeroth order term. The energy has the clearance needed to sum
over precisely the selected cells, including where f vanishes.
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
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_doubled_energy (hsel : FluxTurnSelection S V K H d k P A T)
    (f : E3 → ℝ) {x : E3} (hx : x ∈ S) (hn : x ∉ fluxOmega S P d (2*k)) :
    E (f x ^ 2 / fluxRadius S P d k x ^ 2) ≤ E (2 * (40/(k*d))^2) * fluxEnergy S f x := by
  have hn' : ¬ ∀ p ∈ P, E (2*k * R S d p / 20) < D S p x := fun h => hn ⟨hx,h⟩
  push Not at hn'
  obtain ⟨p,hp,h⟩ := hn'
  rw [show 2*k * R S d p / 20 = 2 * (k * R S d p / 20) by ring] at h
  have hi := hsel.2.2.2.2.2.1 p hp x hx h
  let a := gapBaseCurvature S x
  let c := 40/(k*d)
  have he : (fluxRadius S P d k x)⁻¹ ^ 2 ≤ c^2 * (2*(1+a^2)) := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg) hi 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a-1)]) (sq_nonneg _)
  rw [fluxEnergy,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_eq_mul_inv,← inv_pow]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  calc
    _ = 2*c^2 * ((1+a^2)*f x ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem flux_energy_margin {f : E3 → ℝ} (hd : 0 < d)
    (hf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    ∀ x ∈ S, fluxEnergy S f x ≠ 0 → closedBall x (13/4*d) ⊆ V := by
  intro x hx hne
  by_cases h : x ∈ closure {y ∈ S | f y ≠ 0}
  · obtain ⟨y,⟨hy,hn⟩,hxy⟩ := Metric.mem_closure_iff.mp h d hd
    intro z hz
    refine hf y hy hn (mem_closedBall.mpr ((dist_triangle z x y).trans ?_))
    linarith only [mem_closedBall.mp hz,hxy,hd]
  have he : f =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (isClosed_closure.isOpen_compl.eventually_mem h).filter_mono nhdsWithin_le_nhds] with y hy hn
    by_contra h'
    exact hn (subset_closure ⟨hy,h'⟩)
  have hz : gapBaseGradient S f x = 0 := by
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hx,
      fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]
  exact (hne (by simp [fluxEnergy,hz,he.self_of_nhdsWithin hx])).elim

end RemovableSingularityLean.IntrinsicFlux
