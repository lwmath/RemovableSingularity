/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphChord
public import RemovableSingularityLean.Weights.BandPathAxis
public import RemovableSingularityLean.OneSidedCurvature.TubeBallArea
public import RemovableSingularityLean.RemovalCriteria.WhiteDilationGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic upper area bound for the intrinsic patches in the exceptional count
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

variable {c y w : E3} {C K b : ℝ}

open RemovalCriteria
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem band_graph_upper (he : ‖e‖ = 1) (ha : 0 < a₀) (h : tubeWallUnit S x e a₀ j u)
    {r : ℝ} (hr' : r ≤ 1) :
    let g := fun z => x + a₀ • (j z + u z • e)
    μ (g '' ball 0 r) ≤ E ((3*a₀)^2) * surfaceMeasure Plane (ball 0 r) := by
  intro g
  have ha' : 0 ≤ 3*a₀ := by positivity
  have hlip : LipschitzOnWith (3*a₀).toNNReal g (ball 0 r) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro p hp q hq
    obtain ⟨X,h₀,h₁,hX,hD,hv⟩ := band_graph_segment he ha h hr' hp hq
    have hS : MapsTo X I S := by
      intro t ht
      obtain ⟨z,hz,hz'⟩ := hX ht
      rw [← hz']
      exact (h.2.2 z (ball_subset_ball hr' hz)).1
    have H := (edist_le_intrinsicEDist S (X 0) (X 1)).trans
      (band_path_distance hS hD (by positivity : 0 ≤ 3*a₀*dist p q) hv)
    rw [h₀,h₁,edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
    rw [Real.coe_toNNReal _ ha']
    exact H
  have hb := hlip.hausdorffMeasure_image_le (d := (2 : ℕ)) (by norm_num)
  rw [ENNReal.rpow_natCast, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ ha'] at hb
  norm_num only [Nat.cast_ofNat] at hb
  simp only [surfaceMeasure,smul_apply,smul_eq_mul,ENNReal.ofReal_pow ha']
  rw [mul_left_comm (E (3*a₀) ^ 2)]
  exact mul_le_mul_right hb _

theorem band_rare_area :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set E3} {x : E3} {b : ℝ},
      embedded_surface S → proper_in S P₀ → x ∈ S → ‖x‖ ≤ 1/2 →
      0 < b → b ≤ cappedRadius S (‖x‖/100) x / 2048 →
      μ {y ∈ S | intrinsicEDist S x y < E b} ≤ E (B * b^2) := by
  let A := (surfaceMeasure Plane).real (ball 0 1)
  have ha : 0 < A := white_disk_area_pos zero_lt_one
  have heq : E A = surfaceMeasure Plane (ball 0 1) := by
    refine ENNReal.ofReal_toReal ?_
    intro h
    rw [show A = (surfaceMeasure Plane (ball 0 1)).toReal from rfl,h,ENNReal.toReal_top] at ha
    exact lt_irrefl _ ha
  refine ⟨9*A,by positivity,?_⟩
  intro S x b hs hp hx hh hb hb'
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
  let s := cappedRadius S (‖x‖/100) x
  have hr : 0 < s := cappedRadius_pos hs (by positivity) hx
  have hball : closedBall x s ⊆ P₀ := by
    intro w hw
    have hw' := (mem_closedBall.mp hw).trans (cappedRadius_le_cap (by positivity) S x)
    rw [dist_eq_norm] at hw'
    refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
    · linarith only [norm_le_norm_sub_add w x,hw',hh]
    intro h₀
    rw [show w = 0 from h₀,zero_sub,norm_neg] at hw'
    linarith only [hx',hw']
  obtain ⟨e,j,u,he,hj,hu,hu₀⟩ := tube_ambient_disk hs hp hx (by positivity : 0 < ‖x‖/100) hball
  let a := s/2048
  have h₀ : 0 < a := by unfold a; positivity
  have h₁ : 0 < b/a := by positivity
  have h₂ : b/a ≤ 1 := (div_le_one h₀).mpr hb'
  refine le_trans (measure_mono ?_) ((band_graph_upper he h₀ hu h₂).trans_eq ?_)
  · intro y hy
    exact tube_band_core h₀ h₁ h₂ he hj hu y (by
      simpa only [map_zero,hu₀,zero_smul,add_zero,smul_zero,mul_div_cancel₀ _ h₀.ne'] using hy.2)
  have hd := tube_ball_dilation h₁ 1
  rw [one_mul] at hd
  rw [hd,← heq,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp
  ring


end RemovableSingularityLean.Weights
