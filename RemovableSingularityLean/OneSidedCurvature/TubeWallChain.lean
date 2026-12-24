/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallWeak
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Propagation along the segment between two rank domains

§4. Bisect the segment to make steps of length at
most R. The local lower bound for the q-th power on the previous
R-ball serves as the input for the next ball.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem propagate {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D : Set Plane} {f : Plane → ℝ}, Convex ℝ D →
      (∀ p ∈ D, ∀ (z : Plane) (s b : ℝ), 0 < s → 0 < b → ball z s ⊆ ball p (2 * R) →
        (∀ w ∈ ball z s, b ≤ f w) → ∀ y ∈ ball p R, s ^ 2 * b ≤ C * f y) →
      ∀ {z x : Plane} {s b : ℝ}, z ∈ D → x ∈ D → dist z x ≤ 2 ^ n * R →
      s ∈ Ioc (0 : ℝ) R → 0 < b → (∀ w ∈ ball z s, b ≤ f w) →
      ∀ y ∈ ball x R, s ^ 2 * b ≤ B * f y := by
  induction n with
  | zero =>
    refine ⟨C,hC,?_⟩
    intro D f hc h z x s b _ hx hd hs hb hf
    apply h x hx z s b hs.1 hb _ hf
    intro w hw
    rw [pow_zero,one_mul] at hd
    exact mem_ball.mpr (by linarith only [dist_triangle w z x,mem_ball.mp hw,hd,hs.2])
  | succ n ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B ^ 2 / R ^ 2,by positivity,?_⟩
    intro D f hc hf z x s b hz hx hd hs hb hlow y hy
    let m := midpoint ℝ z x
    have hm : m ∈ D := hc.midpoint_mem hz hx
    have hd' : (2:ℝ)⁻¹ * dist z x ≤ 2 ^ n * R := by
      rw [pow_succ] at hd
      linarith only [hd]
    have h₁ : dist z m ≤ 2 ^ n * R := by
      unfold m
      rw [dist_left_midpoint,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact hd'
    have h₂ : dist m x ≤ 2 ^ n * R := by
      unfold m
      rw [dist_midpoint_right,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact hd'
    have hfirst := h hc hf hz hm h₁ hs hb hlow
    have hsecond := h hc hf hm hx h₂ ⟨hR,le_rfl⟩ (div_pos (mul_pos (sq_pos_of_pos hs.1) hb) hB)
      (fun w hw => (div_le_iff₀' hB).mpr (hfirst w hw)) y hy
    calc
      s ^ 2 * b = B / R ^ 2 * (R ^ 2 * (s ^ 2 * b / B)) := by field_simp
      _ ≤ B / R ^ 2 * (B * f y) := mul_le_mul_of_nonneg_left hsecond (by positivity)
      _ = _ := by ring

theorem tube_wall_chain (hW : planarFluxWeakHarnack) {l₀ K R : ℝ}
    (hl : 0 < l₀) (hK : 0 < K) (hR : 0 < R) (M : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ B : ℝ, 0 < B ∧ ∀ {D D₀ : Set Plane} {g : Plane → ℝ} {X : Plane → Plane →L[ℝ] ℝ},
      Convex ℝ D₀ → (∀ p ∈ D₀, closedBall p (5 * R) ⊆ D) →
      (∀ y ∈ D, 0 < g y ∧
        ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
        ‖X y‖ ≤ K * (|g y| + ‖gradient g y‖) ∧
        l₀ * ‖gradient g y‖ ^ 2 ≤ X y (gradient g y) + K * |g y| * ‖gradient g y‖ ∧
        wallDiv X y ≤ K * (|g y| + ‖gradient g y‖)) →
      ∀ {z x : Plane} {s b : ℝ}, z ∈ D₀ → x ∈ D₀ → dist z x ≤ M →
      s ∈ Ioc (0 : ℝ) R → 0 < b → (∀ w ∈ ball z s, b ≤ g w ^ q) →
      s ^ 2 * b ≤ B * g x ^ q := by
  obtain ⟨C,hC,hw⟩ := hW l₀ K R hl hK hR q hq
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / R) (one_lt_two : (1:ℝ) < 2)
  have hn' := (div_lt_iff₀ hR).mp hn
  obtain ⟨B,hB,h⟩ := propagate hR (zero_lt_one.trans_le hC) n
  refine ⟨B,hB,?_⟩
  intro D D₀ g X hc hball hg z x s b hz hx hd hs hb hlow
  apply h (f := fun y => g y ^ q) hc _ hz hx (hd.trans hn'.le)
    hs hb hlow x (mem_ball_self hR)
  intro p hp
  exact hw p g X (fun y hy => hg y (hball p hp hy))


end RemovableSingularityLean.OneSidedCurvature
