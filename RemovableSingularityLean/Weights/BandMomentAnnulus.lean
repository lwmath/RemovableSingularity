/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideDilation
public import RemovableSingularityLean.LocalGeometry.TSNormal
import RemovableSingularityLean.Foundations.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The annulus in the scaled chart

§7. Restrict the physical variations by a positive dilation.
The normal comes from the full dilated punctured ball and is then
restricted to the open annulus. All margins are in annulus units.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature
open scoped Topology

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_moment_annulus {S : Set E3} {F : E3 → E3 → ℝ} {R : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary F S P₀) (hstable : stable F S P₀)
    (hR : R ∈ Ioc (0:ℝ) 1) :
    let W := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let A := {y : E3 | R • y ∈ S} ∩ W
    let G := fun y : E3 => F ((0:E3) + R • y)
    IsOpen W ∧ W ⊆ ball (0:E3) 1 ∧ embedded_surface A ∧ proper_in A W ∧
    stationary (N := E3) G A W ∧ stable (N := E3) G A W ∧
    ∃ ν : E3 → E3, ContinuousOn ν A ∧ ∀ x ∈ A, euclideanUnitNormal A x (ν x) := by
  intro W A G
  have hw : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hw' : W ⊆ P₀ := by
    intro x hx
    exact ⟨mem_ball_zero_iff.mpr (hx.2.trans (by norm_num)),
      norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/64) hx.1)⟩
  have hmap (U : Set E3) (hu : U ⊆ P₀) :
      (fun y : E3 => (0:E3) + R • y) '' U ⊆ P₀ := by
    rintro _ ⟨y,hy,rfl⟩
    simp only [zero_add]
    refine ⟨mem_ball_zero_iff.mpr ?_,smul_ne_zero hR.1.ne' (hu hy).2⟩
    rw [norm_smul,Real.norm_of_nonneg hR.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hR.2).trans_lt (mem_ball_zero_iff.mp (hu hy).1)
  have h := tube_side_dilation hs hp hstat hstable hR.1 hw (hmap W hw')
  have hfull := tube_side_dilation hs hp hstat hstable hR.1
    (isOpen_ball.sdiff isClosed_singleton) (hmap P₀ (Subset.refl _))
  let T := {y : E3 | R • y ∈ S} ∩ P₀
  have he (U : Set E3) :
      ((fun y : E3 => (0:E3) + R • y) ⁻¹' S) ∩ U = {y : E3 | R • y ∈ S} ∩ U := by
    ext y
    simp
  dsimp only at h hfull
  rw [he] at h hfull
  obtain ⟨ν,_,hc,hn⟩ := ts_normal hfull.1 hfull.2.1
  have ht : A ⊆ T := fun _ hx => ⟨hx.1,hw' hx.2⟩
  refine ⟨hw,hw'.trans sdiff_subset,h.1,h.2.1,h.2.2.1,h.2.2.2,ν,hc.mono ht,?_⟩
  intro x hx
  obtain ⟨hu,f,hf,hv⟩ := hn x (ht hx)
  refine ⟨hu,f,hf.congr ?_,hv⟩
  filter_upwards [hw.mem_nhds hx.2] with y hy
  exact ⟨fun h => ⟨h.1,hy⟩,fun h => ht h⟩

private theorem band_moment_ring_compact (a b : ℝ) :
    IsCompact {x : E3 | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} :=
  (isCompact_closedBall (0:E3) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)

private theorem band_moment_ring_distance {x y : E3} {d : ℝ} (h : y ∈ closedBall x d) :
    ‖x‖-d ≤ ‖y‖ ∧ ‖y‖ ≤ ‖x‖+d := by
  have hh : |‖y‖ - ‖x‖| ≤ d := (abs_norm_sub_norm_le y x).trans (by rw [← dist_eq_norm];exact mem_closedBall.mp h)
  exact ⟨by linarith only [(abs_le.mp hh).1], by linarith only [(abs_le.mp hh).2]⟩

theorem band_moment_annulus_margins {d : ℝ} (hd : d ≤ 1/4096) :
    let W := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let V := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
    let K := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
    let L := {y : E3 | 9/512 ≤ ‖y‖ ∧ ‖y‖ ≤ 48/256}
    IsOpen V ∧ IsCompact K ∧ K ⊆ W ∩ ball (0:E3) (1/4) ∧ IsCompact L ∧ L ⊆ W ∧
    (∀ x ∈ V, closedBall x d ⊆ K) ∧ (∀ x ∈ K, closedBall x (2*d) ⊆ L) ∧
    ∀ x : E3, 1/32 ≤ ‖x‖ → ‖x‖ ≤ 1/8 → closedBall x (30*d) ⊆ V := by
  intro W V K L
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const),band_moment_ring_compact _ _,?_,
    band_moment_ring_compact _ _,?_,?_,?_,?_⟩
  · intro x hx
    have hu : ‖x‖ < 1/4 := hx.2.trans_lt (by norm_num)
    exact ⟨⟨lt_of_lt_of_le (by norm_num) hx.1,hu⟩,mem_ball_zero_iff.mpr hu⟩
  · intro x hx
    exact ⟨lt_of_lt_of_le (by norm_num) hx.1,hx.2.trans_lt (by norm_num)⟩
  · intro x hx y hy
    obtain ⟨hl,hu⟩ := band_moment_ring_distance hy
    exact ⟨by linarith only [hx.1,hl,hd],by linarith only [hx.2,hu,hd]⟩
  · intro x hx y hy
    obtain ⟨hl,hu⟩ := band_moment_ring_distance hy
    exact ⟨by linarith only [hx.1,hl,hd],by linarith only [hx.2,hu,hd]⟩
  intro x hx hx' y hy
  obtain ⟨hl,hu⟩ := band_moment_ring_distance hy
  exact ⟨by linarith only [hx,hl,hd],by linarith only [hx',hu,hd]⟩

end RemovableSingularityLean.Weights
