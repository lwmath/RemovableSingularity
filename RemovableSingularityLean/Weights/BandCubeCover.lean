/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeInterior
public import RemovableSingularityLean.Weights.BandCommonCover
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single ordered family in each retained cube

§6. Changing from the shell radius to the radius of a chosen
surface point costs a factor at most exp 1. No face points are removed.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real Filter Metric LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Topology RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_cube_diameter {x y : E3} {p t : ℝ} {u : Fin 3 → ℝ}
    (hp : 0 < p) (hx : 0 < ‖x‖) (h : bandCube p t u y = bandCube p t u x) :
    ‖y - x‖ ≤ 2*exp 1*p*‖x‖ := by
  let R := bandShellRadius t x
  obtain ⟨hl,hu⟩ := band_shell_radius t hx
  have hr : 0 < R := hx.trans_le hl
  have hw : 0 < p*R := mul_pos hp hr
  have ht : ⌊logRadius y - t⌋ = ⌊logRadius x - t⌋ := congrArg Prod.fst h
  have he : bandShellRadius t y = R := by unfold R bandShellRadius;rw [ht]
  have hb (i : Fin 3) : ‖(y-x) i‖ ≤ p * R := by
    have hh : ⌊bandCubeCoord p t i y - u i⌋ = ⌊bandCubeCoord p t i x - u i⌋ :=
      congrFun (congrArg Prod.snd h) i
    have h₀ := Int.floor_le (bandCubeCoord p t i x - u i)
    have h₁ := Int.lt_floor_add_one (bandCubeCoord p t i x - u i)
    have h₂ := Int.floor_eq_iff.mp hh
    have h' : |bandCubeCoord p t i y - bandCubeCoord p t i x| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [bandCubeCoord,he,bandCubeCoord,← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw,
      one_mul] at h'
    rw [Real.norm_eq_abs]
    exact h'
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
  rw [← EuclideanSpace.norm_sq_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at H
  push_cast at H
  have h' : ‖y-x‖ ≤ 2*(p*R) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    nlinarith only [H,sq_nonneg (p*R)]
  exact h'.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hp.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem band_cube_cover {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ}, 0 < d → ∀ᶠ M : ℝ in atTop,
    ∀ (t : ℝ) (u : Fin 3 → ℝ) (c : E3), c ∈ S ∩ initialBand M (-1) →
      bandCutoff (d*M) ≤ relativeCurvatureRadius S c →
      let e := gapBaseNormal S c c
      let a := cappedRadius S (‖c‖/100) c / 16384
      let p := bandIntermediate (d*M)
      let T := 8*C*(2*exp 1*p)
      ∃ (j : Plane →ₗᵢ[ℝ] E3) (v : ℝ → Plane → ℝ),
        bandCommonList S c e a T j v ∧ T * ‖c‖ ≤ a / 16 ∧
        ∀ y ∈ S, bandCube p t u y = bandCube p t u c →
          ∃ s ∈ bandAtoms S c e T, |s| ≤ T/8 ∧
            ∃ z ∈ ball (0:Plane) (1/4), c + a • (j z + v s z • e) = y := by
  obtain ⟨C,hC,H⟩ := band_common_cover hs hp h
  refine ⟨C,hC,?_⟩
  intro d hd
  filter_upwards [H hd (2*exp 1) (by positivity)] with M hM
  intro t u c hc hd' e a p T
  obtain ⟨j,v,hv,hv',hy⟩ := hM c hc hd'
  exact ⟨j,v,hv,hv',fun y hS hh =>
    hy y hS (band_cube_diameter (by rw [band_intermediate];exact exp_pos _) hc.2.1 hh)⟩

end RemovableSingularityLean.Weights
