/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.WPGraph
public import RemovableSingularityLean.LocalGeometry.WPTransfer

/-!
# Estimate for a prescribed normal intersection

§2. The lift can be supplied as an arbitrary
function. Only the footpoint condition and the intersection equation
are needed on the smaller disk. Uniqueness identifies it with the
regular crossing there, regardless of its values outside.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

theorem nh_prescribed_height {l L r p γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : E →ₗᵢ[ℝ] E3) (u v : E → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i (1/4) u → dt_solution F q n t i (1/4) v →
      ((∀ y ∈ ball 0 1, u y < v y) ∨ ∀ y ∈ ball 0 1, v y < u y) →
      ∀ τ : E → ℝ, |τ 0| ≤ δ →
      (∀ x ∈ ball (0 : E) r,
        let z := x + τ x • graphNormalHorizontal (D u x)
        z ∈ ball 0 1 ∧ u x + τ x * graphNormalVertical (D u x) = v z) →
      0 < |τ 0| ∧ nhHeightBound (fun x => |τ x|) r p γ C := by
  obtain ⟨R,hrR,hR⟩ := exists_between hr'
  obtain ⟨C,δ,hC,hδ,hδ',h⟩ := nh_height_estimate hl hL hr hrR hR hp hγ hγ'
  refine ⟨C,δ,hC,hδ,hδ',?_⟩
  intro F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho t hsmall hmeet
  obtain ⟨hz,he⟩ := hmeet 0 (mem_ball_self hr)
  obtain ⟨hb,w,_,hw,hnorm⟩ :=
    h F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho (t 0) hz he hsmall
  refine ⟨hb,nh_height_congr hr ?_ hnorm⟩
  intro x hx
  obtain ⟨hpos,heq⟩ := hmeet x hx
  exact congrArg abs ((hw x hx).2.2.2.2.1 (t x) hpos heq).symm

end RemovableSingularityLean.LocalGeometry
