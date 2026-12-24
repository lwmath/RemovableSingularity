/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassGraphLength
public import RemovableSingularityLean.RemovalCriteria.WhiteHessian
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.Linarith

/-!
# Curvature control on the selected normalized tangent graph

§4. The intrinsic bound from center selection holds on the graph
because straight segments lift to short paths. Return the position and
Hessian bounds used in the interior regularity estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem mass_graph_bounds {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {Q s : ℝ} (hS : embedded_surface S) (hq : 0 < Q) (hs : s ≤ 1 / 24)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) (h0 : u 0 = 0)
    (hupper : ∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (1 / (8 * Q)) →
      gapBaseCurvature S x ≤ 2 * Q)
    (hg : ∀ y ∈ ball 0 s, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧
      p + Q⁻¹ • (i y + u y • n) ∈ S) :
    ∀ y ∈ ball 0 s, ‖i y + u y • n‖ ≤ 1 ∧
      ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |fderiv ℝ (fderiv ℝ u) y v w| ≤ 54 := by
  intro y hy
  obtain ⟨hb,hpath⟩ := mass_graph_length hq hs hn h0 hg y hy
  refine ⟨hb,?_⟩
  intro v w hv hw
  let G := fun z => i z + u z • n
  let A := fun x : E3 => p + Q⁻¹ • x
  have ht := inv_pos.mpr hq
  have hx : A (G y) ∈ S := (hg y hy).2.2
  have hmem : ∀ᶠ z in 𝓝 y, G z ∈ A ⁻¹' S :=
    (isOpen_ball.eventually_mem hy).mono fun z hz => (hg z hz).2.2
  have hk : gapBaseCurvature (A ⁻¹' S) (G y) ≤ 2 := by
    rw [gapBaseCurvature_dilation ht hS hx]
    exact (inv_mul_le_iff₀ hq).mpr (by rw [mul_comm]; exact hupper _ hx hpath)
  exact (white_hessian_le_curvature (embedded_surface_dilation ht hS) hn hi
    (hg y hy).1 (hg y hy).2.1 hmem hv hw).trans (by linarith only [hk])

end RemovableSingularityLean.OneSidedCurvature
