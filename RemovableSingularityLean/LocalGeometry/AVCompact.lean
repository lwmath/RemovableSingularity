/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVBundle
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth

/-!
# Compact families of unit normals

§2. On a compact subchart, normalizing the lifted Euclidean
unit vectors parametrizes every Riemannian unit vector. Compact induction
gives a compact set of normals above any compact energy window.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Metric
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

private theorem av_compact_chart {e : OpenPartialHomeomorph N E3} {L : Set E3}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hL : IsCompact L) (hl : L ⊆ e.target) :
    IsCompact {p : AVUnit N | p.val.1 ∈ e.symm '' L} := by
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  let S := sphere (0 : E3) 1
  let f (p : E3 × E3) : TangentBundle I₃ N :=
    TotalSpace.mk' E3 (e.symm p.1)
      (chartNormal e p.1 (‖chartNormal e p.1 p.2‖⁻¹ • p.2))
  have hn {y z : E3} (hy : y ∈ L) (hz : z ∈ S) : chartNormal e y z ≠ 0 := by
    intro h
    have hz' := (chartNormal_bijective hc hs (hl hy)).1 (h.trans (map_zero _).symm)
    simp [S, hz'] at hz
  have hf : ContinuousOn f (L ×ˢ S) := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    have hd := contMDiffAt_chartNormal hc hs (hl hy) z
    have hg : ContinuousAt (fun p : E3 × E3 => ‖chartNormal e p.1 p.2‖) (y,z) := by
      simp_rw [norm_eq_sqrt_real_inner]
      exact (hd.inner_bundle hd).continuousAt.sqrt
    have hh := (hg.inv₀ (norm_ne_zero_iff.mpr (hn hy hz))).smul continuousAt_snd
    have hq : ContinuousAt (fun p : E3 × E3 =>
        (p.1, ‖chartNormal e p.1 p.2‖⁻¹ • p.2)) (y,z) := continuousAt_fst.prodMk hh
    exact ((contMDiffAt_chartNormal hc hs (hl hy) _).continuousAt.comp
      (f := fun p : E3 × E3 => (p.1, ‖chartNormal e p.1 p.2‖⁻¹ • p.2)) hq).continuousWithinAt
  rw [Subtype.isCompact_iff]
  convert (hL.prod (isCompact_sphere (0 : E3) 1)).image_of_continuousOn hf using 1
  ext p
  constructor
  · rintro ⟨⟨⟨x',n'⟩,hn'⟩, hx, rfl⟩
    change x' ∈ e.symm '' L at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨z,hz⟩ := (chartNormal_bijective hc hs (hl hy)).2 n'
    change ‖n'‖ = 1 at hn'
    have hz' : z ≠ 0 := by
      intro h
      rw [← hz, h, map_zero, norm_zero] at hn'
      exact zero_ne_one hn'
    refine ⟨(y, ‖z‖⁻¹ • z), ⟨hy, ?_⟩, ?_⟩
    · rw [mem_sphere, dist_zero_right]
      change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz')]
    · dsimp only [f]
      rw [map_smul (chartNormal e y) ‖z‖⁻¹ z, hz, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), hn', mul_one, inv_inv,
        smul_inv_smul₀ (norm_ne_zero_iff.mpr hz'), hz]
  · rintro ⟨⟨y,z⟩, ⟨hy,hz⟩, rfl⟩
    refine ⟨⟨f (y,z),?_⟩, ⟨y,hy,rfl⟩,rfl⟩
    dsimp only [f]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn hy hz))]

/-- The unit normal bundle over a compact set is compact. -/
theorem av_compact {K : Set N} (hk : IsCompact K) : IsCompact {p : AVUnit N | p.val.1 ∈ K} := by
  let P (s : Set N) := ∃ C : Set (AVUnit N), IsCompact C ∧ {p : AVUnit N | p.val.1 ∈ s} ⊆ C
  have h : P K := by
    apply hk.induction_on (p := P)
    · exact ⟨∅, isCompact_empty, fun _ h => h⟩
    · rintro _ _ hst ⟨C,hC,hc⟩
      exact ⟨C, hC, fun _ h => hc (hst h)⟩
    · rintro _ _ ⟨C,hC,hc⟩ ⟨D,hD,hd⟩
      exact ⟨C ∪ D, hC.union hD, fun _ h => h.imp (@hc _) (@hd _)⟩
    · intro x _
      let e := chartAt E3 x
      have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
      have hx : x ∈ e.source := mem_chart_source E3 x
      obtain ⟨L,hL,hxL,hl⟩ := exists_compact_between (isCompact_singleton (x := e x))
        e.open_target (singleton_subset_iff.mpr (e.map_source hx))
      have ht : e.symm '' L ∈ 𝓝 x := by
        filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).preimage_mem_nhds
          (mem_interior_iff_mem_nhds.mp (hxL (mem_singleton _)))] with y hy hy'
        exact ⟨e y, hy', e.left_inv hy⟩
      exact ⟨e.symm '' L, mem_nhdsWithin_of_mem_nhds ht, _, av_compact_chart he hL hl,
        Subset.rfl⟩
  obtain ⟨C,hC,hc⟩ := h
  exact hC.of_isClosed_subset (hk.isClosed.preimage
    ((FiberBundle.continuous_proj E3 (fun x : N => TangentSpace I₃ x)).comp
      continuous_subtype_val)) hc

end RemovableSingularityLean.LocalGeometry
