/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabClosed
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabRestrict
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabCharts
import RemovableSingularityLean.OneSidedCurvature.WeightTilt
import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# Removing the complete small-tilt sections

§4. On the smaller cylinder the union of complete
sections is relatively open and closed. Transfer the actual variation
tests, properness and window normals to its complement.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_slab_remove {S U : Set E3} {F : E3 → E3 → ℝ} {e : E3} {w : E3 → ℝ}
    {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {R : ℝ} (ho : IsOpen U)
    (hs : embedded_surface S) (hp : proper_in S U)
    (hstat : stationary F S U) (hstable : stable F S U)
    (hor : ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧ ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hw : ∀ y ∈ S, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e))
    (hd : ∀ y ∈ S, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) (hR : 0 < R) (hμ : μ S < ⊤) :
    let P := i.toContinuousLinearMap.adjoint
    let D := ball p R
    let G := {y ∈ S | tubeTilt S e w y < 1 / 8}
    let T := {x ∈ S | P x ∈ D} \ tubeSlabWhole G P D
    let V := U ∩ P ⁻¹' D
    (∀ x ∈ T, T ∈ 𝓝[S] x) ∧
    embedded_surface T ∧ proper_in T V ∧ stationary F T V ∧ stable F T V ∧
    ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
      ∃ N : E3 → E3, ContinuousOn N (T ∩ W) ∧ ∀ y ∈ T ∩ W, euclideanUnitNormal T y (N y) := by
  intro P D G T V
  have hgs : G ⊆ S := fun _ h => h.1
  have hloc := (tube_slab_charts hs he hi hw hd).1
  have hlip := white_projection_lipschitz i
  have hc := (tube_slab_closed (p := p) P.continuous hlip hloc hR
    ((measure_mono hgs).trans_lt hμ)).2
  obtain ⟨hsub,hopen⟩ := tube_slab_whole P.continuous (isOpen_ball (x := p) (ε := R)) hloc
  have hV : IsOpen V := ho.inter (isOpen_ball.preimage P.continuous)
  have ht : T ⊆ S ∩ V := fun _ h => ⟨h.1.1,hp.1 h.1.1,h.1.2⟩
  have hto (x) (hx : x ∈ T) : T ∈ 𝓝[S] x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (ht hx).2),
      mem_nhdsWithin_of_mem_nhds (hc x hx.1.2 hx.2)] with y hy hyv hy'
    exact ⟨⟨hy,hyv.2⟩,hy'⟩
  refine ⟨hto,tube_slab_restrict hs hp hstat hstable hor hV inter_subset_left ht hto ?_⟩
  intro x hx hxt
  have hxw : x ∈ tubeSlabWhole G P D := by
    by_contra hn
    exact hxt ⟨⟨hx.1,hx.2.2⟩,hn⟩
  have hg : G ∈ 𝓝[S] x := by
    filter_upwards [self_mem_nhdsWithin,
      ((weight_tilt hs he hw hd 0).1 x hx.1).eventually (gt_mem_nhds (hsub hxw).2)] with y hy hy'
    exact ⟨hy,hy'⟩
  filter_upwards [nhdsWithin_le_of_mem hg (hopen x hxw)] with y hy
  exact fun h => h.2 hy


end RemovableSingularityLean.OneSidedCurvature
