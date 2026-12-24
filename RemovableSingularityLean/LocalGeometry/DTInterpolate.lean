/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTInterpGraph
public import RemovableSingularityLean.LocalGeometry.DTInterpShape
import RemovableSingularityLean.LocalGeometry.DTInterpJet
import RemovableSingularityLean.LocalGeometry.DTJetDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Convergence of the two second fundamental forms

§2. Starting from the first derivative estimate for
the gap, obtain a one-third power modulus on a smaller disk.
The shape and the second fundamental form are compared in common
graph coordinates, for the upward normal in both graphs.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- The uniform rate below vanishes as the central gap tends to zero. -/
theorem dt_interp_tendsto (C : ℝ) :
    Tendsto (fun b : ℝ => C * b ^ ((3 : ℝ)⁻¹)) (𝓝 0) (𝓝 0) := by
  simpa only [mul_zero] using
    (show Tendsto (fun b : ℝ => b) (𝓝 0) (𝓝 0) from tendsto_id).rpow_const_nhds_zero
      (by positivity : 0 < (3 : ℝ)⁻¹) |>.const_mul C

/-- Uniform Hessian, shape operator and second fundamental form
difference from the graph equations and interior gradient estimate. -/
theorem dt_interpolate {l L : ℝ} (hl : 0 < l) (hL : 0 < L)
    (M : ℝ) {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : Plane →ₗᵢ[ℝ] E3) (u v : Plane → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i M u → dt_solution F q n t i M v →
      0 < (v - u) 0 →
      (∀ y ∈ ball 0 R, ‖D (v - u) y‖ ≤ B * (v - u) 0) →
      ∀ x ∈ ball 0 r,
        let a := C * ((v - u) 0) ^ ((3 : ℝ)⁻¹)
        ‖D (D (v - u)) x‖ ≤ a ∧
        ‖graphShape (D v x) (D (D v) x) - graphShape (D u x) (D (D u) x)‖ ≤ a ∧
        ‖dtGraphForm (D v x) (D (D v) x) - dtGraphForm (D u x) (D (D u) x)‖ ≤ a := by
  obtain ⟨H,hH,hgraph⟩ := dt_interp_graph hl hL M (hr.trans hrR) hR
  obtain ⟨J,hJ,hjet⟩ := dt_interp_jet hr hrR hR hB hH
  obtain ⟨K,hK,hshape⟩ := dt_interp_shape H
  let C := max J (K * J)
  refine ⟨C,hJ.trans_le (le_max_left _ _),?_⟩
  intro F hh hf hU hell q n t i u v ht ht' hn hi hu hv hb hg x hx a
  obtain ⟨hju,hhu⟩ := hgraph F hh hf hU hell q n t i u ht ht' hn hi hu
  obtain ⟨hjv,hhv⟩ := hgraph F hh hf hU hell q n t i v ht ht' hn hi hv
  have hsub : ball (0 : Plane) R ⊆ ball 0 1 := ball_subset_ball hR.le
  have hx' : x ∈ ball 0 R := ball_subset_ball hrR.le hx
  have hj := hjet u v _ hb (fun z hz => hu.1 z (hsub hz)) (fun z hz => hv.1 z (hsub hz))
    hju hjv hhu hhv hg x hx
  obtain ⟨hs,hf'⟩ := hshape _ _ (hjv x hx') (hju x hx')
  have hk : K * ‖(D v x, D (D v) x) - (D u x, D (D u) x)‖ ≤ a := by
    refine (mul_le_mul_of_nonneg_left hj hK.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hb.le _)
  refine ⟨?_, hs.trans hk, hf'.trans hk⟩
  rw [(dt_jet_sub (hu.1 x (hsub hx')) (hv.1 x (hsub hx'))).2]
  rw [Prod.norm_def] at hj
  exact (max_le_iff.mp hj).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hb.le _))

end RemovableSingularityLean.LocalGeometry
