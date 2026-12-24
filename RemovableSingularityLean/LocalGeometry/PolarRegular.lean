/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarAngular
public import RemovableSingularityLean.LocalGeometry.PolarBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular polar parameters and comparison

§2. The first loss of rank is exactly the first positive
zero. A ceiling on curvature controls the regular radius. Two-sided
curvature control gives the quadratic error in the normalized density.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


variable {u : E → ℝ} {F W : ℝ × ℝ → E} {I : Set ℝ} {θ t : ℝ}
  {j d : ℝ → ℝ} {N : ℝ → E}

theorem IsGraphPolarRay.metric (h : IsGraphPolarRay u F W θ I j d N)
    (ht : t ∈ I) (hf : DifferentiableAt ℝ F (t, θ)) :
    let L := fderiv ℝ F (t, θ)
    ∀ x y, graphMetric (fderiv ℝ u (F (t, θ))) (L x) (L y) =
      x.1 * y.1 + j t ^ 2 * x.2 * y.2 := by
  obtain ⟨hr, ha, _, hv, hn, ho⟩ := h.2.2.2.2 t ht
  obtain ⟨h₁, h₂⟩ := polar_columns hf hr ha
  exact graphMetric_polar hv hn ho h₁ h₂

theorem IsGraphPolarRay.radial (h : IsGraphPolarRay u F W θ I j d N)
    (ht : t ∈ I) (hf : DifferentiableAt ℝ F (t, θ)) (x : ℝ × ℝ) :
    graphMetric (fderiv ℝ u (F (t, θ))) (W (t, θ)) (fderiv ℝ F (t, θ) x) = x.1 := by
  obtain ⟨hr, ha, _⟩ := h.2.2.2.2 t ht
  rw [← (polar_columns hf hr ha).1, h.metric ht hf]
  simp

/-- At every regular positive parameter up to the first loss of rank the
density is the signed solution itself. This does not require a curvature bound. -/
theorem IsGraphPolarRay.density_before_singular (h : IsGraphPolarRay u F W θ I j d N)
    (ht : 0 < t) (hs : Icc 0 t ⊆ I)
    (hf : ∀ s ∈ Ioc 0 t, DifferentiableAt ℝ F (s, θ))
    (hr : ∀ s ∈ Ioc 0 t, Function.Injective (fderiv ℝ F (s, θ))) :
    0 < j t ∧ polarDensity (fderiv ℝ u (F (t, θ))) (fderiv ℝ F (t, θ)) = j t := by
  have hc : ContinuousOn j (Icc 0 t) := fun s h' =>
    (h.2.2.1 s (hs h')).continuousAt.continuousWithinAt
  have hpos : 0 < j t := by
    have h0 := h.2.2.1 0 (hs (left_mem_Icc.mpr ht.le))
    have hgt := (hasDerivAt_iff_tendsto_slope_left_right.mp h0).2.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < d 0 by rw [h.2.1]; exact one_pos))
    obtain ⟨s, hj', hst⟩ := (hgt.and (Ioo_mem_nhdsGT ht)).exists
    change 0 < slope j 0 s at hj'
    rw [slope_def_field, h.1, sub_zero, sub_zero] at hj'
    have hj : 0 < j s := by simpa only [zero_mul] using (lt_div_iff₀ hst.1).mp hj'
    by_contra! hle
    obtain ⟨r, hr', hzero⟩ := intermediate_value_Icc' hst.2.le
      (hc.mono (Icc_subset_Icc_left hst.1.le)) (show (0 : ℝ) ∈ Icc (j t) (j s) from ⟨hle, hj.le⟩)
    have hm : r ∈ Ioc 0 t := ⟨hst.1.trans_le hr'.1, hr'.2⟩
    exact (polar_injective_iff (h.metric (hs (Ioc_subset_Icc_self hm)) (hf r hm))).mp
      (hr r hm) hzero
  have he := right_mem_Ioc.mpr ht
  exact ⟨hpos, (polarDensity_eq_abs (h.metric (hs (Ioc_subset_Icc_self he)) (hf t he))).trans
    (abs_of_pos hpos)⟩

/-- The comparison radius is chosen before the graph and the ray. -/
theorem exists_regular_polar_radius (C : ℝ) :
    ∃ r > 0, ∀ {u : E → ℝ} {F W : ℝ × ℝ → E} {I : Set ℝ} {θ t : ℝ}
      {j d : ℝ → ℝ} {N : ℝ → E}, IsGraphPolarRay u F W θ I j d N →
      0 < t → t ≤ r → Icc 0 t ⊆ I → DifferentiableAt ℝ F (t, θ) →
      (∀ s ∈ Icc 0 t, graphRayCurvature u (fun a => (F (a, θ), W (a, θ))) s ≤ C) →
      0 < j t ∧ Function.Injective (fderiv ℝ F (t, θ)) ∧
        polarDensity (fderiv ℝ u (F (t, θ))) (fderiv ℝ F (t, θ)) = j t := by
  obtain ⟨r, hr, hcmp⟩ := exists_polar_jacobi_pos_radius C
  refine ⟨r, hr, ?_⟩
  intro u F W I θ t j d N h ht htr hs hf hk
  have hp := hcmp h.1 h.2.1 (fun s hm => h.2.2.1 s (hs hm))
    (fun s hm => h.2.2.2.1 s (hs hm)) hk t (right_mem_Ioc.mpr ht) htr
  have hmet := h.metric (hs (right_mem_Icc.mpr ht.le)) hf
  exact ⟨hp, (polar_injective_iff hmet).mpr hp.ne',
    (polarDensity_eq_abs hmet).trans (abs_of_pos hp)⟩

theorem IsGraphPolarRay.ratio_bound (h : IsGraphPolarRay u F W θ I j d N)
    {C : ℝ} (ht : 0 < t) (hs : Icc 0 t ⊆ I)
    (hk : ∀ s ∈ Icc 0 t, |graphRayCurvature u (fun a => (F (a, θ), W (a, θ))) s| ≤ C)
    (hsmall : C * t ^ 2 ≤ 1 / 2) : |j t / t - 1| ≤ 2 * C * t ^ 2 :=
  abs_polar_jacobi_div_sub_one_le h.1 h.2.1 (fun s hm => h.2.2.1 s (hs hm))
    (fun s hm => h.2.2.2.1 s (hs hm)) hk (right_mem_Ioc.mpr ht) hsmall

end RemovableSingularityLean.LocalGeometry
