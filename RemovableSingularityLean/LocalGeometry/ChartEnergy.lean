/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartDensity
public import RemovableSingularityLean.LocalGeometry.ChartAreaLocal
public import RemovableSingularityLean.LocalGeometry.ChartMeasure
public import RemovableSingularityLean.LocalGeometry.ChartIntegral

/-!
# Transporting the surface energy across the chart

§2. The witness on the Riemannian side supplies local
regularity of the entire deformed set in the window. Combine the area
formula with the normalized normal and the one-homogeneity of the
integrand. No choice of orientation of the surface is required.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Manifold MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {T : Set N} {W : Set E3}

/-- Change variables on an arbitrary measurable window, with the original
energy value, including integrability of the transformed density. -/
theorem chart_has_energy {a : ℝ}
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G) (hw : W ⊆ e.target) (hm : MeasurableSet W)
    (ha : has_energy G T (e.symm '' W) a) :
    has_energy (fun y v => chartIntegrand e G (y, v)) (e '' (T ∩ e.source)) W a := by
  classical
  let A := e '' (T ∩ e.source)
  obtain ⟨hT, d, hd, hsrf, heq⟩ := ha
  have hw' : ∀ y ∈ W, e.symm y ∈ T ↔ y ∈ A := by
    intro y hy
    constructor
    · intro h
      exact ⟨e.symm y, ⟨h, e.map_target (hw hy)⟩, e.right_inv (hw hy)⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      rwa [e.left_inv hx']
  have hi : e.symm '' (A ∩ W) = T ∩ e.symm '' W := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨(hw' _ hy').mpr hy, mem_image_of_mem _ hy'⟩
    · rintro ⟨hy, y, hy', rfl⟩
      exact ⟨y, ⟨(hw' _ hy').mp hy, hy'⟩, rfl⟩
  have hA : MeasurableSet (A ∩ W) := by
    let f := W.piecewise e.symm (fun _ => e.symm 0)
    have hme : Measurable f :=
      (e.symm.continuousOn.mono hw).measurable_piecewise continuousOn_const hm
    have H : A ∩ W = f ⁻¹' (T ∩ e.symm '' W) ∩ W := by
      ext y
      by_cases hy : y ∈ W
      · simp only [mem_inter_iff, mem_preimage, f, piecewise_eq_of_mem _ _ _ hy,
          hw' y hy, mem_image_of_mem e.symm hy, hy, and_true]
      · simp [hy]
    rw [H]
    exact (hme hT).inter hm
  obtain ⟨n, D, hn, hD, hJ⟩ := exists_chart_density he hs hG hw hsrf
  let J := fun y => chartWeight e y * ‖chartNormal e y (n y)‖
  have hpos (y) (hy : y ∈ A ∩ W) : 0 < J y := by
    have ht := hw hy.2
    refine mul_pos (chartWeight_pos he hs ht) (norm_pos_iff.mpr fun h => ?_)
    exact norm_ne_zero_iff.mp ((hn _ hy).1.trans_ne one_ne_zero)
      ((chartNormal_bijective he hs ht).1 (h.trans (map_zero _).symm))
  have ht := (inter_subset_right (s := A) (t := W)).trans hw
  have hmap : Measure.map e ((surfaceMeasure N).restrict (e.symm '' (A ∩ W))) =
      ((surfaceMeasure E3).restrict (A ∩ W)).withDensity (fun y => ENNReal.ofReal (J y)) := by
    apply chart_measure_map hA ht hpos hJ
    intro K hK y hy
    obtain ⟨hny, _, _, f, hf, hD'⟩ := hn y hy
    obtain ⟨U, hu, hyu, harea⟩ := chart_area_local he hs (ht hy) hny hf hD' hK
    exact ⟨U, hu, hyu, fun s _ hs' => harea s (fun _ h => ⟨(hs' h).1.1, (hs' h).2⟩)⟩
  have hd' : IntegrableOn d (e.symm '' (A ∩ W)) (surfaceMeasure N) := hi.symm ▸ hd
  obtain ⟨hdi, hval⟩ := chart_integral_transfer hA ht hpos hJ hD
    (fun y hy => (hn y hy).2.2.1) hmap hd'
  rw [hi] at hval
  exact ⟨hA, D, hdi, fun y hy => (hn y hy).2.1, heq.trans hval.symm⟩

end RemovableSingularityLean.LocalGeometry
