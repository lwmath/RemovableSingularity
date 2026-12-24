/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassGraphCore
public import RemovableSingularityLean.OneSidedCurvature.MassCorePath
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Return the curvature lower bound to the intrinsic disk

§4. Normalize using the reciprocal center curvature. A short
path stays on the same local inverse, so the estimate on the graph
controls the full closed intrinsic core on the original surface.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria
open scoped ENNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem mass_intrinsic_core {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ c < s / 2 ∧
      ∀ {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ},
        let Q := gapBaseCurvature S p
        let A := fun x : E3 => p + Q⁻¹ • x
        let G := fun x => i x + u x • n
        let P := i.toContinuousLinearMap.adjoint
        let H := fderiv ℝ (fderiv ℝ u)
        embedded_surface S → p ∈ S → 0 < Q →
        ‖n‖ = 1 → (∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) →
        u 0 = 0 → fderiv ℝ u 0 = 0 →
        (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 u y ∧ A (G y) ∈ S ∧ P (G y) = y ∧
          (∀ᶠ z in 𝓝 (G y), A z ∈ S → G (P z) = z) ∧
          ∀ v w : Plane, ‖v‖ = 1 → ‖w‖ = 1 → |H y v w| ≤ 54) →
        (∀ y ∈ ball 0 (s / 2), ‖H y - H 0‖ ≤ C * Real.sqrt ‖y‖) →
        ∀ x ∈ S, intrinsicEDist S p x ≤ ENNReal.ofReal (c / Q) →
          Q / 2 ≤ gapBaseCurvature S x := by
  obtain ⟨c,hc,hc',hcs,hcore⟩ := mass_graph_core hs C
  refine ⟨c,hc,hc',hcs,?_⟩
  intro S p n i u Q A G P H hS hp hq hn hi h0 hd hg hosc x hx hdist
  have ht := inv_pos.mpr hq
  have hA : A 0 = p := by simp [A]
  have hG : G 0 = 0 := by simp [G,h0]
  have hk : gapBaseCurvature (A ⁻¹' S) 0 = 1 := by
    have hz : A 0 ∈ S := by rwa [hA]
    rw [gapBaseCurvature_dilation ht hS hz]
    change Q⁻¹ * gapBaseCurvature S (A 0) = 1
    rw [hA]
    exact inv_mul_cancel₀ hq.ne'
  have hinv := (hg 0 (mem_ball_self hs)).2.2.2.1
  rw [hG] at hinv
  have hb := hcore (embedded_surface_dilation (p := p) ht hS) hn hi hk h0 hd hinv
    (fun y hy => ⟨(hg y hy).1,(hg y hy).2.1,(hg y hy).2.2.1,(hg y hy).2.2.2.2⟩) hosc
  let z := Q • (x - p)
  have he : A z = x := by simp [A,z,inv_smul_smul₀ hq.ne']
  have hsmall := hdist.trans_lt (ENNReal.ofReal_lt_ofReal_iff (div_pos hs hq) |>.mpr
    (div_lt_div_of_pos_right (hcs.trans (half_lt_self hs)) hq))
  have hcont : ContinuousOn G (ball 0 s) := fun y hy =>
    (i.continuous.continuousAt.add ((hg y hy).1.continuousAt.smul continuousAt_const)).continuousWithinAt
  have hproj := white_projection_lipschitz i
  have hz : G (P z) = z := mass_core_path hq hproj hG hcont
    (fun y hy => (hg y hy).2.2.2.1) hsmall
  have hnorm : ‖z‖ ≤ c := by
    have hd' := (edist_le_intrinsicEDist S p x).trans hdist
    rw [edist_dist,dist_comm,dist_eq_norm] at hd'
    unfold z
    rw [norm_smul,Real.norm_of_nonneg hq.le]
    exact (le_div_iff₀' hq).mp ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hd')
  have hpz := hproj.dist_le_mul z 0
  have hpz' : ‖P z‖ ≤ ‖z‖ := by simpa [P] using hpz
  have hb' := hb (P z) (mem_closedBall_zero_iff.mpr (hpz'.trans hnorm))
  have hx' : A z ∈ S := by rwa [he]
  change 1 / 2 ≤ gapBaseCurvature (A ⁻¹' S) (G (P z)) at hb'
  rw [hz,gapBaseCurvature_dilation ht hS hx'] at hb'
  change 1 / 2 ≤ Q⁻¹ * gapBaseCurvature S (A z) at hb'
  rw [he,le_inv_mul_iff₀ hq] at hb'
  linarith only [hb']

end RemovableSingularityLean.OneSidedCurvature
