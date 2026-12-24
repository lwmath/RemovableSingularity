/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTInterpGraph
public import RemovableSingularityLean.LocalGeometry.NHBound
import RemovableSingularityLean.LocalGeometry.SLGraph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Uniform Hölder control of the two graph derivatives

For the normal height in §2, keep the full range
of exponents below one. The bound is chosen before the integrand,
the frame and the solution.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- Simultaneous control of the slope and the Hessian on an interior disk. -/
theorem nh_field_jet {l L r γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : E →ₗᵢ[ℝ] E3) (u : E → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i (1/4) u →
      nhBound (ball 0 r) γ B (fun x => (D u x, D (D u) x)) := by
  obtain ⟨H,hH,hjet⟩ := dt_interp_graph hl hL (1/4) hr hr'
  obtain ⟨C,_,hgraph⟩ := graphbound_of_graph_equation hl hL (1/4) hr hr'
    (by norm_num : (1:ℝ) < 2) hγ hγ'
  let B := max (2 * H) C
  have hb : 2 * H ≤ B := le_max_left _ _
  have hb' : H ≤ B := (by linarith : H ≤ 2 * H).trans hb
  refine ⟨B,hH.trans_le hb',?_⟩
  intro F hh hf hU hell q n t i u ht ht' hn hi hu
  obtain ⟨hj,_⟩ := hjet F hh hf hU hell q n t i u ht ht' hn hi hu
  obtain ⟨_,_,_,_,ho,_⟩ :=
    hgraph F hh hf hU hell q n t i u ht ht' hn hi hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  have hsub : ball (0 : E) r ⊆ ball 0 1 := ball_subset_ball hr'.le
  have he (z) (hz : z ∈ ball (0 : E) r) : ‖D u z‖ ≤ H ∧ ‖D (D u) z‖ ≤ H := by
    have h := hj z hz
    rw [Prod.norm_def] at h
    exact max_le_iff.mp h
  refine ⟨fun x hx => (hj x hx).trans hb', ?_⟩
  intro x hx y hy
  rw [Prod.norm_def]
  refine max_le ?_ ((ho x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  change ‖D u x - D u y‖ ≤ B * dist x y ^ γ
  rcases le_or_gt (dist x y) 1 with h | h
  · have hd := (convex_ball (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hu.1 z (hsub hz)).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero) (fun z hz => (he z hz).2) hy hx
    rw [← dist_eq_norm x y] at hd
    exact hd.trans (mul_le_mul hb' (Real.self_le_rpow_of_le_one dist_nonneg h hγ'.le)
      dist_nonneg (hH.le.trans hb'))
  · have hs := (norm_sub_le (D u x) (D u y)).trans (add_le_add (he x hx).1 (he y hy).1)
    rw [← two_mul] at hs
    exact (hs.trans hb).trans (le_mul_of_one_le_right (hH.le.trans hb')
      (Real.one_le_rpow h.le hγ.le))

end RemovableSingularityLean.LocalGeometry
