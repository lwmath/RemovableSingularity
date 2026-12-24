/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSNormal
import RemovableSingularityLean.LocalGeometry.TSSide
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Foundations.Extension

/-!
# Two-sidedness in the punctured unit ball

§2. The two sides are open subsets of the ambient punctured
ball, each accumulating at every point of the surface. The same
global normal works on all connected components, even when the
surface has infinitely many components.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open RemovalCriteria

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3}

/-- Two open sides with the whole surface as common relative boundary. -/
theorem ts_separation (hs : embedded_surface S) (hp : proper_in S P₀) :
    ∃ V W : Set E3, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ V ∪ W = P₀ \ S ∧
      closure V ∩ closure W ∩ P₀ = S := by
  obtain ⟨_,_,hf,hd⟩ := ts_choice hs hp
  exact ts_sides (isOpen_ball.sdiff isClosed_singleton) hp hf hd

private theorem ts_component_open (hs : embedded_surface S) {x : E3} (hx : x ∈ S) :
    ∃ V : Set E3, IsOpen V ∧ connectedComponentIn S x = S ∩ V := by
  let := locallyConnectedSpace_gap_surface hs
  have hc : IsOpen (connectedComponent (⟨x,hx⟩ : S)) := isOpen_connectedComponent
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp hc
  refine ⟨V,hV,?_⟩
  rw [connectedComponentIn_eq_image hx, ← he, image_preimage_eq_inter_range,
    Subtype.range_val, inter_comm]

/-- Every component is two-sided. The normal restricts to a unit normal
for the component itself, whose complement also splits into open sides. -/
theorem ts_two_sided (hs : embedded_surface S) (hp : proper_in S P₀) :
    ∃ N : E3 → E3, ContDiffOn ℝ 1 N S ∧ ContinuousOn N S ∧
      (∀ y ∈ S, euclideanUnitNormal S y (N y)) ∧
      ∀ x ∈ S, let C := connectedComponentIn S x
        ContinuousOn N C ∧ (∀ y ∈ C, euclideanUnitNormal C y (N y)) ∧
        ∃ V W : Set E3, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ V ∪ W = P₀ \ C ∧
          closure V ∩ closure W ∩ P₀ = C := by
  obtain ⟨N,hc,hN,hn⟩ := ts_normal hs hp
  refine ⟨N,hc,hN,hn,?_⟩
  intro x hx C
  obtain ⟨V,hV,he⟩ := ts_component_open hs hx
  have hC : embedded_surface C := by
    change embedded_surface (connectedComponentIn S x)
    rw [he]
    exact hs.inter_open hV
  refine ⟨hN.mono (connectedComponentIn_subset S x),?_,ts_separation hC (hp.component hx)⟩
  intro y hy
  obtain ⟨h,f,hf,ht⟩ := hn y (connectedComponentIn_subset S x hy)
  refine ⟨h,f,hf.congr ?_,ht⟩
  change S =ᶠ[𝓝 y] connectedComponentIn S x
  rw [he]
  have hyV : y ∈ V := (show y ∈ S ∩ V from he ▸ hy).2
  filter_upwards [hV.mem_nhds hyV] with z hz
  exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩

end RemovableSingularityLean.LocalGeometry
