/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartIntegrand
public import RemovableSingularityLean.LocalGeometry.ChartScale
public import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.LocalGeometry.ChartDilation
import RemovableSingularityLean.RemovalCriteria.WhiteChartEnergy
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Rescaling the energy in a Riemannian chart

§2. The chart and dilation identities apply in both directions
on the same surface window. The energy witnesses themselves supply
measurability of the part of the window meeting the surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Manifold
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [MeasurableSpace N] [BorelSpace N]
  {e : OpenPartialHomeomorph N E3}

private theorem rs_measurable {B : Set E3} (hB : B ⊆ e.target)
    (hm : MeasurableSet (e.symm '' B)) : MeasurableSet B := by
  have ht := e.open_target.measurableSet
  have h : MeasurableSet ((Subtype.val : e.target → E3) ⁻¹' B) := by
    apply (e.symm.continuousOn.measurableEmbedding ht e.symm.injOn).measurableSet_image.mp
    rwa [Set.image_domRestrict, inter_eq_self_of_subset_left hB]
  have hi := (MeasurableEmbedding.subtype_coe ht).measurableSet_image' h
  rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left hB] at hi

variable [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {T : Set N} {W : Set E3} {b t : ℝ}

/-- The coordinate surface automatically cuts the window down to the chart target. -/
theorem rs_chart_energy
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) :
    has_energy G T (e.symm '' (e.target ∩ W)) b ↔
      has_energy (fun y v => chartIntegrand e G (y, v)) (e '' (T ∩ e.source)) W b := by
  let A := e '' (T ∩ e.source)
  have ht : A ∩ W ⊆ e.target := by
    rintro y ⟨⟨x, hx, rfl⟩, _⟩
    exact e.map_source hx.2
  have hi : e.symm '' (A ∩ W) = T ∩ e.symm '' (e.target ∩ W) := by
    ext x
    constructor
    · rintro ⟨y, ⟨⟨z, hz, rfl⟩, hy⟩, rfl⟩
      exact ⟨(e.left_inv hz.2).symm ▸ hz.1,
        mem_image_of_mem e.symm ⟨e.map_source hz.2, hy⟩⟩
    · rintro ⟨hx, y, ⟨hy, hw⟩, rfl⟩
      exact ⟨y, ⟨⟨e.symm y, ⟨hx, e.map_target hy⟩, e.right_inv hy⟩, hw⟩, rfl⟩
  have hN : has_energy G T (e.symm '' (e.target ∩ W)) b ↔
      has_energy G T (e.symm '' (A ∩ W)) b := by
    unfold has_energy
    rw [hi, ← inter_assoc, inter_self]
  have hE : has_energy (fun y v => chartIntegrand e G (y, v)) A W b ↔
      has_energy (fun y v => chartIntegrand e G (y, v)) A (A ∩ W) b := by
    unfold has_energy
    rw [← inter_assoc, inter_self]
  constructor
  · intro h
    have hm : MeasurableSet (e.symm '' (A ∩ W)) := by rw [hi]; exact h.1
    exact hE.mpr (chart_has_energy he hs hG ht (rs_measurable ht hm) (hN.mp h))
  · intro h
    exact hN.mpr (RemovalCriteria.white_chart_energy he hs hG ht h.1 (hE.mp h))

/-- After rescaling, the surface is the full inverse image of the chart
surface. The energy in the corresponding manifold window has factor `t²`. -/
theorem rs_energy
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) (x₀ : E3) (ht : 0 < t) :
    let a := fun y : E3 => x₀ + t • y
    has_energy G T (e.symm '' (e.target ∩ a '' W)) (t ^ 2 * b) ↔
      has_energy (fun y v => chartScale (chartIntegrand e G) x₀ t (y, v))
        (a ⁻¹' (e '' (T ∩ e.source))) W b := by
  intro a
  have ha : Function.Surjective a := fun x =>
    ⟨t⁻¹ • (x - x₀), by simp only [a, smul_inv_smul₀ ht.ne', add_sub_cancel]⟩
  refine (rs_chart_energy he hs hG).trans ?_
  have h := has_energy_chart_dilation_iff (G := fun y v => chartIntegrand e G (y, v))
    (x₀ := x₀) (S := a ⁻¹' (e '' (T ∩ e.source))) (W := W) (b := b) ht
  rw [Set.image_preimage_eq _ ha] at h
  exact h

/-- For a window mapped into the chart, no target restriction is needed. -/
theorem rs_energy_of_subset
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) (x₀ : E3) (ht : 0 < t)
    (hw : (fun y : E3 => x₀ + t • y) '' W ⊆ e.target) :
    let a := fun y : E3 => x₀ + t • y
    has_energy G T (e.symm '' (a '' W)) (t ^ 2 * b) ↔
      has_energy (fun y v => chartScale (chartIntegrand e G) x₀ t (y, v))
        (a ⁻¹' (e '' (T ∩ e.source))) W b := by
  simpa only [inter_eq_self_of_subset_right hw] using
    (rs_energy (T := T) (W := W) (b := b) he hs hG x₀ ht)

end RemovableSingularityLean.LocalGeometry
