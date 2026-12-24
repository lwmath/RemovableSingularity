/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabGlue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Continuation until the first layer meeting the marked region

§4. Expand the disk around a point in fixed
increments. The old section determines the next one whenever its
image avoids the stopping region. A failure to cover the disk
therefore gives an entire convex subdomain with a marked point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {G : Set E3} {P : E3 → Plane}

open AffineMap

private theorem tube_slab_layer {D : Set Plane} {x : Plane} {r s : ℝ} (hc : Convex ℝ D)
    (hx : x ∈ D) (hr : 0 < r) (hs : 0 < s) :
    ∀ y ∈ D ∩ ball x (r + s), ∃ a ∈ D ∩ ball x r, dist y a < s := by
  intro y hy
  let b := r / (r + s)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_iff₀ (by positivity : 0 < r + s)).mpr (by linarith only [hs])
  have hd : dist x y < r + s := (dist_comm _ _).trans_lt (mem_ball.mp hy.2)
  have he : b * (r + s) = r := div_mul_cancel₀ _ (by positivity : r + s ≠ 0)
  refine ⟨lineMap x y b,⟨hc.lineMap_mem hx hy.1 ⟨hb.le,hb'⟩,?_⟩,?_⟩
  · rw [mem_ball,dist_lineMap_left,Real.norm_of_nonneg hb.le]
    exact (mul_lt_mul_of_pos_left hd hb).trans_eq he
  rw [dist_comm,dist_lineMap_right,Real.norm_of_nonneg (sub_nonneg.mpr hb')]
  have hpos : 0 < 1 - b := sub_pos.mpr
    ((div_lt_iff₀ (by positivity : 0 < r + s)).mpr (by linarith only [hs]))
  exact (mul_lt_mul_of_pos_left hd hpos).trans_eq (by rw [sub_mul,one_mul,he]; ring)

theorem tube_slab_stop {S A : Set E3} {p : Plane} {x : E3} {R t : ℝ}
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hgs : G ⊆ S) (ht : 0 < t) (hx : x ∈ S) (hxa : x ∉ A) (hpx : P x ∈ ball p R) :
    let D := ball p R
    (∀ q ∈ S, P q ∈ D → q ∉ A →
      ∃ g : Plane → E3, g (P q) = q ∧ ContinuousOn g (ball (P q) (t / 4)) ∧
        ∀ y ∈ ball (P q) (t / 4), g y ∈ G ∧ P (g y) = y) →
    (∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u D ∧ ∀ y ∈ D, u y ∈ G ∧ P (u y) = y) ∨
    ∃ (r : ℝ) (u : Plane → E3), t / 16 ≤ r ∧ u (P x) = x ∧
      ContinuousOn u (D ∩ ball (P x) r) ∧ (∀ y ∈ D ∩ ball (P x) r, u y ∈ G ∧ P (u y) = y) ∧
      ∃ z ∈ D ∩ ball (P x) r, u z ∈ A := by
  intro D hchart
  by_cases hstop : ∃ (r : ℝ) (u : Plane → E3), t / 16 ≤ r ∧ u (P x) = x ∧
      ContinuousOn u (D ∩ ball (P x) r) ∧ (∀ y ∈ D ∩ ball (P x) r, u y ∈ G ∧ P (u y) = y) ∧
      ∃ z ∈ D ∩ ball (P x) r, u z ∈ A
  · exact Or.inr hstop
  left
  let s := t / 16
  have hs : 0 < s := by unfold s; positivity
  let r := fun n : ℕ => s + n * s
  have hr (n) : s ≤ r n := le_add_of_nonneg_right (by positivity)
  have hr₀ (n) := hs.trans_le (hr n)
  let V := fun n => D ∩ ball (P x) (r n)
  have hc : Convex ℝ D := convex_ball p R
  have hmem (n) : P x ∈ V n := ⟨hpx,mem_ball_self (hr₀ n)⟩
  have hstep (n : ℕ) : ∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u (V n) ∧
      ∀ y ∈ V n, u y ∈ G ∧ P (u y) = y := by
    induction n with
    | zero =>
      obtain ⟨g,hg,hc',hm⟩ := hchart x hx hpx hxa
      have hi : V 0 ⊆ ball (P x) (t / 4) :=
        inter_subset_right.trans (ball_subset_ball (by
          simp only [r,Nat.cast_zero,zero_mul,add_zero,s]
          linarith only [ht]))
      exact ⟨g,hg,hc'.mono hi,fun y hy => hm y (hi hy)⟩
    | succ n ih =>
      obtain ⟨u,hu,huc,hm⟩ := ih
      have hnext (y) (hy : y ∈ V (n+1)) : ∃ a ∈ V n, dist y a < t / 4 / 2 := by
        have hyl : y ∈ D ∩ ball (P x) (r n + s) := by
          rw [show r n + s = r (n+1) by simp only [r,Nat.cast_add,Nat.cast_one]; ring]
          exact hy
        obtain ⟨a,ha,ha'⟩ := tube_slab_layer hc hpx (hr₀ n) hs y hyl
        exact ⟨a,ha,ha'.trans_le (by unfold s; linarith only [ht])⟩
      obtain ⟨v,hv,hvm,he⟩ := tube_slab_glue hloc (hc.inter (convex_ball _ _)) huc hm
        (by positivity : 0 < t / 4) hnext (by
          intro y hy
          have hna : u y ∉ A := fun ha => hstop ⟨r n,u,hr n,hu,huc,hm,y,hy,ha⟩
          obtain ⟨hg,hp'⟩ := hm y hy
          have hg' := hchart (u y) (hgs hg) (hp'.symm ▸ hy.1) hna
          rwa [hp'] at hg')
      exact ⟨v,(he ⟨hmem _,hmem n⟩).trans hu,hv,hvm⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * R / s)
  have hin : D ⊆ V n := by
    intro y hy
    refine ⟨hy,mem_ball.mpr ?_⟩
    have hu := (div_lt_iff₀ hs).mp hn
    unfold r
    linarith only [hu,hs,dist_triangle y p (P x),mem_ball.mp hy,mem_ball.mp hpx,dist_comm p (P x)]
  obtain ⟨u,hu,huc,hm⟩ := hstep n
  exact ⟨u,hu,huc.mono hin,fun y hy => hm y (hin hy)⟩


end RemovableSingularityLean.OneSidedCurvature
