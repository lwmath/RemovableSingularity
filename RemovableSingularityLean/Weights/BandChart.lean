/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartStationary
import RemovableSingularityLean.OneSidedCurvature.TubeSlabRestrict

/-!
# The wall estimate on the chosen rescaling

§2 and §6. Use the same dilated surface as in
the growth alternative. For the wall theorem take the translated
and dilated chart itself in the maximal atlas and transport both
variations again in this chart.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle ENNReal

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) 1
local notation "P₀" => (B \ {(0 : E3)})
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {e : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}
  [IsRiemannianManifold I₃ N] [MeasurableSpace N] [BorelSpace N]
  {S Ω : Set N} {p : N} {t : ℝ}



theorem band_chart {W : Set N} (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hep : p ∈ e.source) (ho : IsOpen W) (hw : p ∈ W) (hW : W ⊆ Ω)
    (hG : elliptic_integrand G) (hstat : stationary G S (Ω \ {p}))
    (hstable : stable G S (W \ {p})) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      let a := fun y : E3 => e p + s • y
      let T := (a ⁻¹' (e '' (S ∩ e.source))) ∩ B
      proper_in T P₀ →
      ∃ φ : OpenPartialHomeomorph N E3, φ ∈ IsManifold.maximalAtlas I₃ ∞ N ∧
        K ⊆ φ.target ∧ (∀ y, φ.symm y = e.symm (a y)) ∧
        stationary (fun y n => chartIntegrand φ G (y,n)) T P₀ ∧
        stable (fun y n => chartIntegrand φ G (y,n)) T P₀ := by
  have hn := e.image_mem_nhds hep (Filter.inter_mem (e.open_source.mem_nhds hep) (ho.mem_nhds hw))
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp hn
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ge_mem_nhds hr)] with s hpos hs
  intro a T hp
  have hsp : 0 < s := hpos
  let L : E3 ≃ₜ E3 := (Homeomorph.smulOfNeZero s hsp.ne').trans (Homeomorph.addLeft (e p))
  let φ := e.transHomeomorph L.symm
  have hφ : φ ∈ IsManifold.maximalAtlas I₃ ∞ N := by
    have hc : ContDiff ℝ ∞ L := by
      change ContDiff ℝ ∞ (fun y : E3 => e p + s • y)
      fun_prop
    have hi : ContDiff ℝ ∞ L.symm := by
      change ContDiff ℝ ∞ (fun y : E3 => s⁻¹ • (-e p + y))
      fun_prop
    apply φ.mem_maximalAtlas_of_contMDiffOn
    · exact hi.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp hc.contMDiff.contMDiffOn
        (fun _ hx => hx)
  have hmem {y} (hy : y ∈ K) : a y ∈ e '' (e.source ∩ W) := by
    apply hsub
    change e p + s • y ∈ closedBall (e p) r
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hsp.le]
    exact (mul_le_of_le_one_right hsp.le (mem_closedBall_zero_iff.mp hy)).trans hs
  have hu : P₀ ⊆ φ '' (φ.source ∩ (W \ {p})) := by
    intro y hy
    obtain ⟨x,hx,heq⟩ := hmem (ball_subset_closedBall hy.1)
    refine ⟨x,⟨hx.1,hx.2,?_⟩,?_⟩
    · rintro (rfl : x = p)
      have hz : s • y = 0 := add_left_cancel (heq.symm.trans (add_zero _).symm)
      exact hy.2 ((smul_eq_zero.mp hz).resolve_left hsp.ne')
    · exact L.symm_apply_eq.mpr heq
  have hΩ : P₀ ⊆ φ '' (φ.source ∩ (Ω \ {p})) :=
    hu.trans (image_mono (inter_subset_inter_right _ (sdiff_subset_sdiff_left hW)))
  have ht : φ '' (S ∩ φ.source) ∩ P₀ = T := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,hy⟩,hy'⟩
      exact ⟨⟨x,hx,L.symm_apply_eq.mp hy⟩,hy'.1⟩
    · intro hy
      obtain ⟨x,hx,heq⟩ := hy.1
      exact ⟨⟨x,hx,L.symm_apply_eq.mpr heq⟩,hp.1 hy⟩
  have hO : IsOpen P₀ := isOpen_ball.sdiff isClosed_singleton
  refine ⟨φ,hφ,?_,fun _ => rfl,tube_slab_restrict_test hp hO hΩ hp.1 ht
    (chart_stationary hφ hG hstat),tube_slab_restrict_test hp hO hu hp.1 ht
      (chart_stable hφ hG hstable)⟩
  intro y hy
  obtain ⟨x,hx,heq⟩ := hmem hy
  change a y ∈ e.target
  exact heq ▸ e.map_source hx.1

end RemovableSingularityLean.Weights
