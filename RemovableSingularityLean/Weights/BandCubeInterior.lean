/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeGrid
import RemovableSingularityLean.Weights.BandInitialSlope
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior points retain all short normal and vertical segments

§6. The boundary estimate is for the initial point only.
Every point reached by either comparison stays in the same shell and cube.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real

variable {x y : E3} {p t ε ℓ : ℝ} {u : Fin 3 → ℝ}

theorem band_shell_radius (t : ℝ) (hx : 0 < ‖x‖) :
    ‖x‖ ≤ bandShellRadius t x ∧ bandShellRadius t x ≤ exp 1 * ‖x‖ := by
  have hh : ‖x‖ = exp (-logRadius x) := by rw [logRadius,neg_neg,exp_log hx]
  have hl := Int.floor_le (logRadius x - t)
  have hu := Int.lt_floor_add_one (logRadius x - t)
  rw [hh,bandShellRadius,← exp_add]
  exact ⟨exp_le_exp.mpr (by linarith),exp_le_exp.mpr (by linarith)⟩

private theorem band_floor_of_strip {f : E3 → ℝ} (h : x ∉ bandStrip f ε t)
    (hd : |f x - f y| ≤ ε) : ⌊f y - t⌋ = ⌊f x - t⌋ := by
  let k := ⌊f x - t⌋
  have h₀ : (k : ℝ) ≤ f x - t := Int.floor_le _
  have h₁ : f x - t < (k : ℝ)+1 := Int.lt_floor_add_one _
  apply Int.floor_eq_iff.mpr
  rw [abs_le] at hd
  constructor
  · by_contra! h'
    exact h ⟨k,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  by_contra! h'
  refine h ⟨k+1,?_⟩
  rw [Int.cast_add,Int.cast_one,abs_le]
  constructor <;> linarith

theorem band_cube_interior (hx : 0 < ‖x‖) (hp : 0 < p) (hℓ : 0 ≤ ℓ) (hu : ℓ ≤ 1/2)
    (hs : 2*ℓ ≤ ε) (hc : ℓ ≤ ε*p) (hf : x ∉ bandFaces ε p t u)
    (hd : ‖x-y‖ ≤ ℓ * ‖x‖) : bandCube p t u y = bandCube p t u x := by
  have hy : 0 < ‖y‖ := by
    linarith only [(abs_le.mp ((abs_norm_sub_norm_le _ _).trans hd)).2,
      mul_le_mul_of_nonneg_right hu hx.le,hx]
  have hlog := band_initial_log (M := 0) hx hy hℓ hu hd
  rw [sub_zero,sub_zero] at hlog
  have ht := band_floor_of_strip (f := logRadius) (ε := ε) (t := t)
    (fun h => hf (Or.inl h)) (hlog.trans hs)
  have he : bandShellRadius t y = bandShellRadius t x := by rw [bandShellRadius,ht,bandShellRadius]
  refine Prod.ext ht (funext fun i => ?_)
  apply band_floor_of_strip (f := bandCubeCoord p t i) (ε := ε)
    (fun h => hf (Or.inr (mem_iUnion.mpr ⟨i,h⟩)))
  have hr := (band_shell_radius t hx).1
  have hpos := hx.trans_le hr
  rw [bandCubeCoord,bandCubeCoord,he,← sub_div,abs_div,abs_of_pos (mul_pos hp hpos),
    div_le_iff₀ (mul_pos hp hpos),← mul_assoc]
  have h := PiLp.norm_apply_le (x-y) i
  rw [Real.norm_eq_abs] at h
  exact h.trans (hd.trans (mul_le_mul hc hr hx.le (hℓ.trans hc)))

end RemovableSingularityLean.Weights
