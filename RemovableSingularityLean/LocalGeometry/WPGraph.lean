/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.WPNorm
public import RemovableSingularityLean.LocalGeometry.NHChoose
public import RemovableSingularityLean.LocalGeometry.DTJetSolution
import RemovableSingularityLean.OneSidedCurvature.NHNormalSobolev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute normal height in the graph units

§2. Sum the component estimates of
`OneSidedCurvature.nh_normal_sobolev`. Keep one signed lift, one
family of weak Hessian entries, and one constant for both norms.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- The actual central intersection fixes the scale. All constants
precede the integrand, the frame, both graphs and the intersection. -/
theorem nh_height_estimate {l L r R p γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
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
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : E) 1 →
      u 0 + s * graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ δ → 0 < |s| ∧ ∃ t : E → ℝ, t 0 = s ∧ nhCross u v t r R ∧
        nhHeightBound (fun x => |t x|) r p γ C := by
  obtain ⟨K,δ,hK,hδ,hδ',_,h⟩ :=
    OneSidedCurvature.nh_normal_sobolev hl hL hr hrR hR hp hγ hγ'
  refine ⟨10*K,δ,by positivity,hδ,hδ',?_⟩
  intro F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho s hz he hs
  obtain ⟨hb,t,ht₀,hc,h₁,h₂,h₃,hm,hl,hy,a,_,_,Z,hZ⟩ :=
    h F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho s hz he hs
  refine ⟨hb,t,ht₀,hc,?_⟩
  subst s
  exact nh_norm_sum hr hγ hK hb h₁ h₂ h₃ hm hl hy (fun i j => a • Z i j)
    (fun i j => ⟨(hZ i j).2.1,(hZ i j).2.2.2⟩)

end RemovableSingularityLean.LocalGeometry
