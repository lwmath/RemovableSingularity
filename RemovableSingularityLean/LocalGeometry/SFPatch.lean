/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.LocalGeometry.ChartDensity
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceChart

/-!
# Compact parameter patches on an embedded surface

§2. Shrinking a regular coordinate graph inside the ambient
chart gives an injectively immersed closed disk in any prescribed window.
The disk still covers a relative neighborhood in the original surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Bundle Set Filter Metric
open scoped Bundle ContDiff Manifold Topology RealInnerProductSpace

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {S W : Set N}

/-- A compact parametrization with full rank, covering a relative neighborhood. -/
theorem sf_patch (hs : embedded_surface S) (ho : IsOpen W) {x : N} (hx : x ∈ S ∩ W) :
    ∃ (U : Set N) (f : Plane → N) (k : Set Plane), IsOpen U ∧ x ∈ U ∧
      S ∩ U ⊆ f '' k ∧ f '' k ⊆ S ∩ W ∧ IsCompact k ∧ InjOn f k ∧
      (∀ a ∈ k, ContMDiffAt I₂ I₃ 1 f a) ∧
      (∀ a ∈ k, Function.Injective (mfderiv I₂ I₃ f a)) ∧ ∀ a ∈ k, ∀ᶠ u in 𝓝 a, f u ∈ S := by
  let e := chartAt E3 x
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas x
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hd := contMDiffOn_symm_of_mem_maximalAtlas he
  have hx' : x ∈ e.source := mem_chart_source E3 x
  have hy := e.map_source hx'
  obtain ⟨g,hg⟩ := hs x hx.1
  let A := e '' (S ∩ e.source)
  have hg' := defines_surface_at_chart hc hd hy (f := g) (T := S) (k := 2)
    (by rwa [e.left_inv hx'])
  have hy' : e x ∈ A := mem_image_of_mem e ⟨hx.1,hx'⟩
  obtain ⟨X,s,_,hs₀,hs',hX₀,hX,hI,hA,hD,_,hcov⟩ := exists_gap_surface_chart hg' hy'
  have ht (a) (ha : a ∈ s) : X a ∈ e.target :=
    e.mapsTo.image_subset (image_mono inter_subset_right (hA ha))
  have hm (a) (ha : a ∈ s) : e.symm (X a) ∈ S := by
    obtain ⟨y,⟨hyS,hye⟩,heq⟩ := hA ha
    rwa [← heq,e.left_inv hye]
  have hw : ∀ᶠ a in 𝓝 (0 : Plane), e.symm (X a) ∈ W :=
    ((e.continuousAt_symm (ht 0 hs')).comp (hX.continuousOn.continuousAt
      (hs₀.mem_nhds hs'))).eventually (ho.eventually_mem (by
        change e.symm (X 0) ∈ W
        rw [hX₀,e.left_inv hx']
        exact hx.2))
  obtain ⟨r,hr,hk⟩ := nhds_basis_closedBall.mem_iff.mp ((hs₀.eventually_mem hs').and hw)
  let k := closedBall (0 : Plane) r
  have hks : k ⊆ s := fun _ h => (hk h).1
  obtain ⟨V,hV,hyV,hVA⟩ := mem_nhdsWithin.mp (hcov k (closedBall_mem_nhds _ hr))
  obtain ⟨U,hU,hUo,hxU⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx') ((e.continuousAt hx').preimage_mem_nhds
      (hV.mem_nhds hyV)))
  have hX' (a) (ha : a ∈ k) : ContMDiffAt I₂ I₃ 1 X a :=
    contMDiffAt_iff_contDiffAt.mpr
      ((hX.contDiffAt (hs₀.mem_nhds (hks ha))).of_le (by norm_num))
  have hD' (a) (ha : a ∈ k) : ContMDiffAt I₃ I₃ 1 e.symm (X a) :=
    (hd.contMDiffAt (e.open_target.mem_nhds (ht a (hks ha)))).of_le (by simp)
  refine ⟨U,e.symm ∘ X,k,hUo,hxU,?_,?_,isCompact_closedBall _ _,?_,
    fun a ha => (hD' a ha).comp a (hX' a ha),?_,?_⟩
  · intro y hyS
    obtain ⟨hye,hyv⟩ := hU hyS.2
    obtain ⟨a,ha,heq⟩ := hVA ⟨hyv,mem_image_of_mem e ⟨hyS.1,hye⟩⟩
    exact ⟨a,ha,(congrArg e.symm heq).trans (e.left_inv hye)⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨hm a (hks ha),(hk ha).2⟩
  · intro a ha b hb heq
    exact hI (hks ha) (hks hb) (e.symm.injOn (ht a (hks ha)) (ht b (hks hb)) heq)
  · intro a ha
    rw [mfderiv_comp _ ((hD' a ha).mdifferentiableAt one_ne_zero)
      ((hX' a ha).mdifferentiableAt one_ne_zero),mfderiv_eq_fderiv]
    exact (chartLift_bijective hc hd (ht a (hks ha))).1.comp (hD a (hks ha))
  · intro a ha
    exact (hs₀.eventually_mem (hks ha)).mono hm

end RemovableSingularityLean.LocalGeometry
