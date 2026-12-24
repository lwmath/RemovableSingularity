/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHFieldJet
import RemovableSingularityLean.LocalGeometry.NHFieldCompose
import Mathlib.Tactic.Linarith

/-!
# Uniform normal field estimates for a classical graph

§2. The two components are taken in the common
frame of the original graphs. The bounds for their first derivatives
are in operator norm.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- With small slope, the unit normal is uniformly C¹ with Hölder first
derivatives of each fixed exponent strictly between zero and one. -/
theorem nh_field {l L r γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ H : ℝ, 0 < H ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i (1/4) u →
      let V := ball (0 : Plane) r
      let N := fun x => graphNormalHorizontal (D u x)
      let a := fun x => graphNormalVertical (D u x)
      (∀ x ∈ V, ContDiffAt ℝ 1 N x ∧ ContDiffAt ℝ 1 a x) ∧
      nhBound V γ H N ∧ nhBound V γ H a ∧
      nhBound V γ H (D N) ∧ nhBound V γ H (D a) ∧ nhBound V γ H (D (D u)) := by
  obtain ⟨B,hB,hjet⟩ := nh_field_jet hl hL hr hr' hγ hγ'
  obtain ⟨P,hP,hhor⟩ := nh_field_compose
    ((contDiff_graphNormalHorizontal (E := Plane)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) hB
  obtain ⟨Q,hQ,hvert⟩ := nh_field_compose
    ((contDiff_graphNormalVertical (E := Plane)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)) hB
  let H := B + P + Q
  have hb : B ≤ H := by unfold H; linarith
  have hp : P ≤ H := by unfold H; linarith
  have hq : Q ≤ H := by unfold H; linarith
  refine ⟨H,hB.trans_le hb,?_⟩
  intro F hh hf hU hell q n t i u ht ht' hn hi hu V N a
  have hj := hjet F hh hf hU hell q n t i u ht ht' hn hi hu
  have hc : ∀ x ∈ V, ContDiffAt ℝ 2 u x := fun x hx => hu.1 x (ball_subset_ball hr'.le hx)
  obtain ⟨hN,hN₀,hN₁⟩ := hhor V γ u hc hj
  obtain ⟨ha,ha₀,ha₁⟩ := hvert V γ u hc hj
  refine ⟨fun x hx => ⟨hN x hx,ha x hx⟩, nh_mono hN₀ hp, nh_mono ha₀ hq,
    nh_mono hN₁ hp, nh_mono ha₁ hq, nh_mono ?_ hb⟩
  constructor
  · intro x hx
    have h := hj.1 x hx
    rw [Prod.norm_def] at h
    exact (max_le_iff.mp h).2
  · intro x hx y hy
    have h := hj.2 x hx y hy
    rw [Prod.norm_def] at h
    exact (max_le_iff.mp h).2

end RemovableSingularityLean.LocalGeometry
