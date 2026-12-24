/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphChord
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Return a nearby graphical sheet to the central normal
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

theorem band_central_lift (hs : embedded_surface S) (hx : x ∈ S)
    (hb : 0 < b) (hC : 1 ≤ C)
    (h : tubeFixedLift S c e b t C K 1)
    (hd : intrinsicEDist S c x < ENNReal.ofReal (b / 2))
    (ht' : t ≤ ‖c + t • e - x‖) :
    let y := c + t • e
    ∃ z ∈ S, tubeNormalStep S (C * ‖y - x‖) x z ∧
      intrinsicEDist S y z ≤ ENNReal.ofReal (3 * ((1+C) * ‖y - x‖)) := by
  intro y
  obtain ⟨j,u,v,H,hunit,hj,_,hv,_,_,hv₀,_,_,_,_,hh,_,hcov,_,_,_,_,_,_,hl⟩ := h
  obtain ⟨q,hq,hx'⟩ := hcov x hd
  obtain ⟨hp,_,_,_,hy',_,hpos,_,_,hbound,_,_,hn,hz⟩ := hl q hq
  let m := NormedSpace.normalize (e - j (gradient u q))
  let z := x + (b * H q) • m
  dsimp only at hx' hz hn hy'
  rw [hx'] at hz hn hy'
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hb' : b * H q ≤ C * ‖y-x‖ := by
    refine (mul_le_mul_of_nonneg_left hbound hb.le).trans ?_
    rw [hh,mul_left_comm,mul_div_cancel₀ _ hb.ne']
    exact mul_le_mul_of_nonneg_left ht' hc.le
  refine ⟨z,hz,⟨m,hn,_,⟨mul_pos hb hpos,hb'⟩,rfl⟩,?_⟩
  have hm : ‖m‖ = 1 := by
    change m = gapBaseNormal S x x ∨ m = -gapBaseNormal S x x at hn
    rcases hn with h|h <;> simp only [h,norm_neg,norm_gapBaseNormal hs hx]
  have hzx : ‖z-x‖ ≤ C * ‖y-x‖ := by
    unfold z
    rwa [add_sub_cancel_left,norm_smul,hm,mul_one,Real.norm_of_nonneg (mul_pos hb hpos).le]
  have hh' := (band_graph_chord hb hunit hj hv (mem_ball_self (by norm_num)) hp).2
  have hy : c + b • (j 0 + v 0 • e) = y := by
    simp only [hv₀,map_zero,zero_add,smul_smul,mul_div_cancel₀ _ hb.ne',y]
  dsimp only at hh'
  rw [hy,← hy'] at hh'
  refine hh'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  change ‖y-z‖ ≤ _
  rw [add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub y x z).trans (add_le_add le_rfl
    ((norm_sub_rev x z).trans_le hzx))


end RemovableSingularityLean.Weights
