/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSNormal
import RemovableSingularityLean.LocalGeometry.TSCharts
import RemovableSingularityLean.LocalGeometry.TSCore
import RemovableSingularityLean.LocalGeometry.TSTransition
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Two-sidedness in the open tube

§2 and §4. Use the local side transitions of the
punctured-ball argument. On a simply connected open set the identity
lifts to the two-sheeted covering. The chosen sheet fixes the signs of
the local defining gradients on every component.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry RemovalCriteria

theorem tube_side_normal {S U : Set E3} (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) [SimplyConnectedSpace U] :
    ∃ N : E3 → E3, ContDiffOn ℝ 1 N S ∧ ContinuousOn N S ∧
      ∀ x ∈ S, euclideanUnitNormal S x (N x) := by
  classical
  let : LocallyPathConnectedSpace U := ho.locallyPathConnectedSpace
  choose f W hw hm hf using fun i : U => ts_chart hs hp i.property
  let V := fun i : U => (Subtype.val : U → E3) ⁻¹' W i
  let τ := fun i j (x : U) => tsFlip S (f i) (f j) x.val
  have hd (i x : U) (h : x ∈ V i) : defines_surface_at 2 (f i) S x.val := (hf i _ h).1
  have hloc (i j x : U) (hi : x ∈ V i) (hj : x ∈ V j) :
      ∀ᶠ y in 𝓝 x, τ i j y = τ i j x :=
    continuous_subtype_val.continuousAt.eventually (ts_flip_local (hd i x hi) (hd j x hj))
  let Z := tsCore V (fun i => (hw i).preimage continuous_subtype_val) hm τ
    (fun _ _ _ => ts_flip_self _ _ _) hloc
    (fun i j k x hi hj hk => ts_flip_cocycle (hd i x hi) (hd j x hj) (hd k x hk))
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := Bool) (E := Z.Fiber)
  let a := Classical.arbitrary U
  obtain ⟨s,⟨_,hproj⟩,_⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id U) a ⟨a,false⟩ rfl
  obtain ⟨d,hbits⟩ := ts_section_bits (τ := τ) Z (fun _ => rfl) (fun _ _ _ _ => rfl)
    s s.continuous (fun x => congrFun hproj x)
  let F : E3 → E3 → ℝ := fun x => if h : x ∈ U then f ⟨x,h⟩ else 0
  let D : E3 → Bool := fun x => if h : x ∈ U then d ⟨x,h⟩ else false
  have hF (x : U) : F x.val = f x := dite_eq_left x.property
  have hD (x : U) : D x.val = d x := dite_eq_left x.property
  refine ts_normal_of_choice (f := F) (d := D) hp.1 ?_ ?_
  · intro x hx
    rw [show F x = f ⟨x,hx⟩ from hF ⟨x,hx⟩]
    exact hd _ ⟨x,hx⟩ (hm _)
  intro x hx
  rw [← ho.nhdsWithin_eq hx, nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  filter_upwards [hbits ⟨x,hx⟩] with y hy
  rw [hF y,hD y,show F x = f ⟨x,hx⟩ from hF ⟨x,hx⟩,show D x = d ⟨x,hx⟩ from hD ⟨x,hx⟩]
  exact hy

end RemovableSingularityLean.OneSidedCurvature
