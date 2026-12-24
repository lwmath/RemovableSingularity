/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapInterior
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A smaller open image in the surface

Shrink inside the parameter domain. At every image point the affine
inverse identifies the smaller patch with a relative neighborhood. Only
this smaller patch is used to cover the surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S : Set Space} {s : Set Plane} {X : Plane → Space} {p : Space}
  {Q : Space →L[ℝ] Plane}

/-- Restrict to a relatively compact parameter ball while retaining a
relatively open image. The affine inverse works on the whole image. -/
theorem exists_gap_surface_piece
    (hs : IsOpen s) (h0 : 0 ∈ s) (hx : X 0 = p) (hX : MapsTo X s S)
    (hQ : ∀ x ∈ s, Q (X x - p) = x) (hcov : ∀ x ∈ s, X '' s ∈ 𝓝[S] (X x)) :
    ∃ (t : Set Plane) (O : Set Space), IsOpen t ∧ 0 ∈ t ∧ IsCompact (closure t) ∧
      closure t ⊆ s ∧ IsOpen O ∧ p ∈ O ∧ S ∩ O = X '' t ∧
      ∀ x ∈ t, X '' t ∈ 𝓝[S] (X x) := by
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds h0)
  let t := ball (0 : Plane) r
  let O := interior (Sᶜ ∪ X '' t)
  have ht : t ⊆ s := ball_subset_closedBall.trans hr'
  have hrel (x) (ha : x ∈ t) : X '' t ∈ 𝓝[S] (X x) := by
    have hc : Continuous (fun z => Q (z - p)) :=
      Q.continuous.comp (continuous_id.sub continuous_const)
    have hmem : t ∈ 𝓝 (Q (X x - p)) := by
      rw [hQ x (ht ha)]
      exact isOpen_ball.mem_nhds ha
    filter_upwards [hcov x (ht ha), mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.preimage_mem_nhds hmem)] with z hz hz'
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨y, ?_, rfl⟩
    change Q (X y - p) ∈ t at hz'
    rwa [hQ y hy] at hz'
  have him : X '' t ⊆ O := by
    rintro _ ⟨x, ha, rfl⟩
    obtain ⟨u, hu, hx', hsub⟩ := mem_nhdsWithin.mp (hrel x ha)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hu.mem_nhds hx'] with y hy
    exact or_iff_not_imp_left.mpr fun h => hsub ⟨hy, not_not.mp h⟩
  have ht0 : 0 ∈ t := mem_ball_self hr
  have hcl : closure t ⊆ closedBall 0 r := closure_minimal ball_subset_closedBall isClosed_closedBall
  refine ⟨t, O, isOpen_ball, ht0, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl,
    hcl.trans hr', isOpen_interior, him ⟨0, ht0, hx⟩, ?_, hrel⟩
  exact Subset.antisymm (fun _ hy => (interior_subset hy.2).resolve_left (not_not.mpr hy.1))
    (subset_inter ((Set.image_mono ht).trans hX.image_subset) him)

/-- Local Lipschitz control in the ambient distance from the C¹
coordinate height and the affine inverse on the surface. -/
theorem gap_height_lipschitz_at {h : Space → ℝ} {x : Plane}
    (hs : IsOpen s) (hx : x ∈ s) (hQ : ∀ u ∈ s, Q (X u - p) = u)
    (hcov : X '' s ∈ 𝓝[S] (X x)) (hh : ContDiffOn ℝ 1 (h ∘ X) s) :
    ∃ K, ∃ t ∈ 𝓝[S] (X x), LipschitzOnWith K h t := by
  let f := fun y => Q (y - p)
  have hc : ContDiff ℝ 1 f := Q.contDiff.comp (contDiff_id.sub contDiff_const)
  have hcx : ContDiffAt ℝ 1 (h ∘ X) (f (X x)) := by
    rw [show f (X x) = x from hQ x hx]
    exact hh.contDiffAt (hs.mem_nhds hx)
  obtain ⟨K, t, ht, hL⟩ := (hcx.comp (X x) hc.contDiffAt).exists_lipschitzOnWith
  refine ⟨K, t ∩ X '' s, inter_mem (mem_nhdsWithin_of_mem_nhds ht) hcov, ?_⟩
  rintro _ ⟨hu, y, hy, rfl⟩ _ ⟨hv, z, hz, rfl⟩
  simpa only [Function.comp_apply, f, hQ y hy, hQ z hz] using hL hu hv

end RemovableSingularityLean.LocalGeometry
