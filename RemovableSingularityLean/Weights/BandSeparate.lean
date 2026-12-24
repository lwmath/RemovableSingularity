/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMass
import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# Intrinsic separation of points counted on one normal

§6. A noncentral hit has a relatively open graph over the
common plane. Its intrinsic disk cannot meet that line a second time.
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


open RemovalCriteria MeasureTheory
open scoped InnerProductSpace

theorem band_separate {S : Set E3} {x n e : E3} {a t C H ε : ℝ} (hx : 0 < ‖x‖)
    (hn : ‖n‖ = 1) (he : e = n ∨ e = -n) (ha : 0 < a)
    (heq : x + (|t| * ‖x‖) • e = bandPoint x n t)
    (hg : tubeFixedHeight S x e a (|t| * ‖x‖) C H ε) {b : ℝ} (hbt : b ≠ t) :
    E a ≤ intrinsicEDist S (bandPoint x n t) (bandPoint x n b) := by
  obtain ⟨i,u,v,_,he',hi,_,hv,_,_,hv0,_⟩ := hg
  let g := fun z => x + a • (i z + v z • e)
  have he0 : g 0 = bandPoint x n t := by
    simp only [g,map_zero,zero_add,hv0,smul_smul,mul_div_cancel₀ _ ha.ne',heq]
  by_contra! h
  have hh : intrinsicEDist S (g 0) (bandPoint x n b) < E (a * 1) := by
    rwa [he0,mul_one]
  obtain ⟨z,_,hz⟩ := tube_band_core ha zero_lt_one le_rfl he' hi hv _ hh
  let P := i.toContinuousLinearMap.adjoint
  have hPi (w) : P (i w) = w := DFunLike.congr_fun i.adjoint_comp_self w
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he' hi,map_zero,real_inner_self_eq_norm_sq,he',one_pow,one_smul,sub_self]
  have hPn : P n = 0 := by
    rcases he with rfl|rfl
    · exact hPe
    · simpa only [map_neg,neg_eq_zero] using hPe
  have he'': a • (i z + v z • e) = (b * ‖x‖) • n := add_left_cancel hz
  have hz' := congrArg P he''
  simp only [map_smul,map_add,hPi,hPe,hPn,smul_zero,add_zero] at hz'
  have hz0 := (smul_eq_zero.mp hz').resolve_left ha.ne'
  exact hbt (band_point_injective hx hn (hz.symm.trans (by rw [hz0]; exact he0)))

end RemovableSingularityLean.Weights
