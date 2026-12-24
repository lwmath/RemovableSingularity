/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnLipschitz
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extending the stopping time across the angular seam

§7. The extension uses the two values at the seam.
Only its restriction to the half-open interval agrees with the
chosen stopping function.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

theorem band_moment_cell_times (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) :
    ∃ (L : ℝ≥0) (τ : ℝ → ℝ), LipschitzWith L τ ∧ EqOn τ (T p) Θ ∧
      ∀ φ ∈ Ioo (-π) (3*π), ∃ θ ∈ Θ, τ φ = T p θ ∧
        ∀ t ∈ Ioo 0 (2*d), A p (t,φ) = A p (t,θ) := by
  obtain ⟨⟨L,hL⟩,_,he,hseam,_⟩ := flux_turn_lipschitz hs hp ho hd hk hsel hp'
  obtain ⟨_,hper,_⟩ := flux_turn_continuous hs hp ho hd hk hsel hp'
  obtain ⟨g,hg,hg'⟩ := hL.extend_real
  let τ := fun φ => g (min φ π) + g (max φ π - 2*π) - g π
  have hτ : ∃ L, LipschitzWith L τ :=
    ⟨_,((hg.comp (LipschitzWith.id.min_const π)).add
      (hg.comp ((LipschitzWith.id.max_const π).sub (LipschitzWith.const (2*π))))).sub
      (LipschitzWith.const (g π))⟩
  have heq : EqOn τ (T p) Θ := by
    intro θ hθ
    have hπ := neg_le_self Real.pi_pos.le
    unfold τ
    rw [min_eq_left hθ.2,max_eq_right hθ.2,show π - 2*π = -π by ring,
      ← hg' (left_mem_Icc.mpr hπ),hseam,hg' (right_mem_Icc.mpr hπ),
      add_sub_cancel_right,← hg' (Ioc_subset_Icc_self hθ),he hθ]
  obtain ⟨M,hM⟩ := hτ
  refine ⟨M,τ,hM,heq,?_⟩
  intro φ hφ
  rcases le_or_gt φ π with h|h
  · exact ⟨φ,⟨hφ.1,h⟩,heq ⟨hφ.1,h⟩,fun _ _ => rfl⟩
  have hu : φ - 2*π ∈ Θ := ⟨by linarith only [h],by linarith only [hφ.2]⟩
  refine ⟨φ-2*π,hu,?_,?_⟩
  · unfold τ
    rw [min_eq_right h.le,max_eq_left h.le,add_sub_cancel_left,
      ← hg' (Ioc_subset_Icc_self hu),he hu]
  intro t ht
  simpa only [sub_add_cancel] using hper t ht (φ-2*π)

theorem band_moment_cell_seam (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k) :
    let τ := fluxClosedStop (T p)
    ∀ φ ∈ I, ∃ θ ∈ Θ, τ φ = T p θ ∧ ∀ t ∈ Ioo 0 (2*d), A p (t,φ) = A p (t,θ) := by
  intro τ φ hφ
  obtain ⟨_,_,he,hseam,_⟩ := flux_turn_lipschitz hs hp ho hd hk hsel hp'
  obtain ⟨_,hper,_⟩ := flux_turn_continuous hs hp ho hd hk hsel hp'
  rcases hφ.1.eq_or_lt with h|h
  · subst φ
    have hπ := right_mem_Ioc.mpr ((neg_lt_zero.mpr Real.pi_pos).trans Real.pi_pos)
    refine ⟨π,hπ,hseam.trans (he hπ),fun t ht => ?_⟩
    simpa only [two_mul,neg_add_cancel_left] using (hper t ht (-π)).symm
  exact ⟨φ,⟨h,hφ.2⟩,he ⟨h,hφ.2⟩,fun _ _ => rfl⟩

end RemovableSingularityLean.Weights
