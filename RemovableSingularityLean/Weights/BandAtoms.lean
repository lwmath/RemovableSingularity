/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandNeighbors
import Mathlib.Tactic.Linarith

/-!
# Isolating a point of the normal count

§6. Use signed heights in units of the distance
to the puncture. A relatively open graph through a point on
the line isolates its height, with either choice of side.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

@[expose] noncomputable def bandPoint (x n : E3) (t : ℝ) : E3 := x + (t * ‖x‖) • n

@[expose] def bandAtoms (S : Set E3) (x n : E3) (T : ℝ) : Set ℝ :=
  {t | |t| ≤ T ∧ bandPoint x n t ∈ S}

theorem band_point_injective {x n : E3} (hx : 0 < ‖x‖) (hn : ‖n‖ = 1) :
    Function.Injective (bandPoint x n) := by
  intro u v he
  have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  exact mul_right_cancel₀ hx.ne' (smul_left_injective ℝ hn' (add_left_cancel he))

theorem band_point_continuous (x n : E3) : Continuous (bandPoint x n) := by
  unfold bandPoint
  fun_prop

theorem band_atom_isolated {S : Set E3} {x n e : E3} {T t a : ℝ}
    {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    (hx : 0 < ‖x‖) (hn : ‖n‖ = 1) (he : e = n ∨ e = -n) (ha : 0 < a)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hg : tubeWallUnit S x e a i u)
    (h0 : x + (a * u 0) • e = bandPoint x n t) :
    ∀ᶠ v in 𝓝[bandAtoms S x n T] t, v = t := by
  let g := fun z => x + a • (i z + u z • e)
  have heq : g 0 = bandPoint x n t := by
    simpa only [g,map_zero,zero_add,smul_smul] using h0
  have hmem : g '' ball 0 1 ∈ 𝓝[S] (bandPoint x n t) :=
    heq ▸ (hg.2.2 0 (mem_ball_self zero_lt_one)).2
  have hlim : Tendsto (bandPoint x n) (𝓝[bandAtoms S x n T] t) (𝓝[S] (bandPoint x n t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(band_point_continuous x n).continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun _ hv => hv.2⟩
  filter_upwards [hlim hmem] with v hv
  obtain ⟨z,_,hz⟩ := hv
  have hz' : a • (i z + u z • e) = (v * ‖x‖) • n := add_left_cancel hz
  have ho : ⟪e,i z⟫ = 0 := (hi _).mpr ⟨z,rfl⟩
  have ho' : ⟪n,i z⟫ = 0 := by
    rcases he with rfl | rfl
    · exact ho
    · simpa only [inner_neg_left,neg_eq_zero] using ho
  have h := congrArg (fun w : E3 => ⟪w,i z⟫) hz'
  rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,ho,real_inner_smul_left,
    ho',real_inner_self_eq_norm_sq,mul_zero,add_zero,mul_zero] at h
  have hz0 : z = 0 := by
    rw [i.norm_map] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left ha.ne'))
  exact band_point_injective hx hn (hz.symm.trans (by rw [hz0,heq]))

end RemovableSingularityLean.Weights
