/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.NormNum

/-!
# Rescaling the tangent graph at a selected center

§4. Dilation by the center curvature preserves the slope.
The relative neighborhood of each graph point gives the local inverse
on the rescaled surface even in the presence of other sheets.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Convert a tangent graph of radius s / Q into a graph of radius s,
using the adjoint of the original frame for its projection. -/
theorem mass_scale_graph {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    {Q s : ℝ} {P : E3 →L[ℝ] Plane} :
    let F := fun a => p + (i a + u a • n)
    let B := ball (0 : Plane) (s / Q)
    0 < Q → ‖n‖ = 1 → (∀ a, ⟪n, i a⟫ = 0) → u 0 = 0 → fderiv ℝ u 0 = 0 →
    ContDiffOn ℝ 2 u B → (∀ a ∈ B, ‖fderiv ℝ u a‖ ≤ 4 / 3) →
    (∀ w, i (P w) + ⟪n, w⟫ • n = w) →
    (∀ a ∈ B, F a ∈ S ∧ P (F a) - P p = a ∧ F '' B ∈ 𝓝[S] (F a)) →
    ∃ v : Plane → ℝ,
      let G := fun x => i x + v x • n
      let A := fun x : E3 => p + Q⁻¹ • x
      let L := i.toContinuousLinearMap.adjoint
      (∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w) ∧ v 0 = 0 ∧ fderiv ℝ v 0 = 0 ∧
      ∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧
        A (G y) ∈ S ∧ L (G y) = y ∧ (∀ᶠ z in 𝓝 (G y), A z ∈ S → G (L z) = z) := by
  intro F B hq hn ho h0 hd hu hs hp hf
  have hi (w : E3) : ⟪n, w⟫ = 0 ↔ ∃ z, i z = w := by
    constructor
    · intro hw
      exact ⟨P w, by simpa only [hw, zero_smul, add_zero] using hp w⟩
    · rintro ⟨z, rfl⟩
      exact ho z
  let v := Q • fun x : Plane => u (Q⁻¹ • x)
  have hv (x : Plane) : fderiv ℝ v x = fderiv ℝ u (Q⁻¹ • x) := by
    unfold v
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_inv_smul₀ hq.ne']
  refine ⟨v, ?_⟩
  intro G A L
  have hL (w : E3) : L w = P w :=
    i.injective ((white_projection_split hn hi w).trans (eq_sub_of_add_eq (hp w)).symm)
  have hproj (w : E3) : P (A w) - P p = Q⁻¹ • L w := by
    unfold A
    rw [map_add, map_smul, add_sub_cancel_left, hL]
  have hA (x : Plane) : A (G x) = F (Q⁻¹ • x) := by
    unfold A G F v
    rw [smul_add, map_smul, Pi.smul_apply, smul_assoc, inv_smul_smul₀ hq.ne']
  refine ⟨hi, by simp only [v, Pi.smul_apply, smul_zero, h0], by rw [hv, smul_zero, hd], ?_⟩
  intro y hy
  have hy' : Q⁻¹ • y ∈ B := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hq).le, ← div_eq_inv_mul]
    exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hy) hq
  obtain ⟨hm, he, hnear⟩ := hf _ hy'
  refine ⟨?_, ?_, by rwa [hA], ?_, ?_⟩
  · have hc : ContDiffAt ℝ 2 (fun x : Plane => Q⁻¹ • x) y := contDiffAt_id.const_smul _
    exact ((hu.contDiffAt (isOpen_ball.mem_nhds hy')).comp y hc).const_smul Q
  · rw [hv]
    exact (hs _ hy').trans (by norm_num)
  · apply smul_right_injective Plane (inv_ne_zero hq.ne')
    change Q⁻¹ • L (G y) = Q⁻¹ • y
    rw [← hproj, hA, he]
  · have hc : Continuous A := continuous_const.add (continuous_id.const_smul Q⁻¹)
    rw [← hA y] at hnear
    have hloc : ∀ᶠ w in 𝓝 (A (G y)), w ∈ S → w ∈ F '' B := eventually_nhdsWithin_iff.mp hnear
    filter_upwards [(hc.tendsto (G y)).eventually hloc] with z hz hzS
    obtain ⟨a, ha, haz⟩ := hz hzS
    have hinj : Function.Injective A := fun _ _ h =>
      smul_right_injective E3 (inv_ne_zero hq.ne') (add_left_cancel h)
    apply hinj
    rw [hA, ← hproj, ← haz, (hf a ha).2.1]

end RemovableSingularityLean.OneSidedCurvature
