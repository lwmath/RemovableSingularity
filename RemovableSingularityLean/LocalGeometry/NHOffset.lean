/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMoment
public import RemovableSingularityLean.LocalGeometry.NHOffsetInterior
public import RemovableSingularityLean.LocalGeometry.NHMoving
import Mathlib.Tactic.Positivity

/-!
# The Lᵖ cost of evaluating a Hessian at the displaced point

§2. The translation radius, moment and comparison
constants are all chosen before the graph and the displacement.
The inverse Lipschitz bound is taken on the domain subtype.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ
open scoped ENNReal

local notation "Ω" => ball (0 : E3) 1
local notation "Hess" => Plane →L[ℝ] Plane →L[ℝ] ℝ

/-- A displacement of size at most Kb gives an interior Hessian
difference bounded linearly in b for every finite p > 1. -/
theorem nh_offset {l L r R p K : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hp : 1 < p) (hK : 0 < K) :
    ∃ J δ : ℝ, 0 < J ∧ 0 < δ ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ N : E3, ‖N‖ = 1 →
        ‖D (Function.uncurry F) (x, N)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, N)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, N)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ N : E3, ‖N‖ = 1 → ∀ w, ⟪N, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) N w w) →
    ∀ (q N : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ),
      0 < t → t ≤ 1 → ‖N‖ = 1 → (∀ w, ⟪N, i w⟫ = 0) →
      dt_solution F q N t i (1 / 4) u →
      ∀ (g : Plane → Plane) (b : ℝ), 0 < b → b ≤ δ →
      (∀ x ∈ ball (0 : Plane) r, x + g x ∈ ball 0 R ∧ ‖g x‖ ≤ K * b) →
      LipschitzOnWith 2 (fun x => x + g x) (ball 0 r) →
      AntilipschitzWith 2 (fun x : ball (0 : Plane) r => (x : Plane) + g x) →
      let μ := volume.restrict (ball (0 : Plane) r)
      let f := fun x => D (D u) (x + g x) - D (D u) x
      MemLp f (ENNReal.ofReal p) μ ∧ lpNorm f (ENNReal.ofReal p) μ ≤ J * b := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max p 2)
  have hpn := (le_max_left _ _).trans hn.le
  have hn' : 2 ≤ n := by exact_mod_cast ((le_max_right _ _).trans hn.le)
  obtain ⟨C,d,hC,hd,hRd,hfixed⟩ := nh_moment hl hL (hr.trans hrR) hR n hn'
  obtain ⟨M,hM,hmove⟩ := nh_moving (F := Hess) (n := n) hrR hd hRd hC
  obtain ⟨J,hJ,hbound⟩ :=
    nh_offset_interior (F := Hess) (zero_lt_one.trans hp) hpn hrR hR hK hM
  refine ⟨J, d / (2 * K), hJ, by positivity, ?_⟩
  intro F hh hf hU hell q N t i u ht ht' hN hi hu g b hb hb' hmem hl ha
  have hc : ContinuousOn (D (D u)) (ball 0 1) := by
    intro x hx
    exact ((((hu.1 x hx).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
      le_rfl).continuousAt).continuousWithinAt
  have hsmall : 2 * (K * b) ≤ d := by
    rw [← mul_assoc, mul_comm _ b]
    exact (le_div_iff₀ (by positivity : 0 < 2 * K)).mp hb'
  exact hbound _ g b hc hb (fun x hx => (hmem x hx).1) hl
    (hmove _ hc (hfixed F hh hf hU hell q N t i u ht ht' hN hi hu) g (K * b)
      (mul_pos hK hb) hsmall hmem hl ha)

end RemovableSingularityLean.LocalGeometry
