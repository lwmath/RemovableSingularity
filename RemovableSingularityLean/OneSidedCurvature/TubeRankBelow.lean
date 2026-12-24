/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabRestrict
public import RemovableSingularityLean.RemovalCriteria.WhiteLift

/-!
# Restriction to sheets below a given section

§4. Strict height inequalities persist locally. At equal height
the projection identifies the point with the section, whose image
contains a relative neighborhood. Thus the lower sheets form a union
of components in the cylinder.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_rank_below {S U : Set E3} {F : E3 → E3 → ℝ} {e : E3}
    {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {R : ℝ} {u : Plane → E3} (ho : IsOpen U)
    (hs : embedded_surface S) (hp : proper_in S U)
    (hstat : stationary F S U) (hstable : stable F S U)
    (hor : ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧ ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) :
    let P := i.toContinuousLinearMap.adjoint
    let D := ball p R
    let V := U ∩ P ⁻¹' D
    let T := {x ∈ S | P x ∈ D ∧ ⟪e,x⟫ < ⟪e,u (P x)⟫}
    ContinuousOn u D →
    (∀ y ∈ D, u y ∈ S ∧ P (u y) = y ∧ u '' D ∈ 𝓝[S] (u y)) →
    embedded_surface T ∧ proper_in T V ∧ stationary F T V ∧ stable F T V ∧
    ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
      ∃ N : E3 → E3, ContinuousOn N (T ∩ W) ∧ ∀ y ∈ T ∩ W, euclideanUnitNormal T y (N y) := by
  intro P D V T hu hg
  have hv : IsOpen V := ho.inter (isOpen_ball.preimage P.continuous)
  have ht : T ⊆ S ∩ V := fun _ h => ⟨h.1, hp.1 h.1, h.2.1⟩
  have hh : Continuous (fun x : E3 => ⟪e,x⟫) := (innerSL ℝ e).continuous
  have hc (x) (hx : P x ∈ D) : ContinuousAt (fun z => ⟪e,u (P z)⟫) x :=
    hh.continuousAt.comp ((hu.continuousAt (isOpen_ball.mem_nhds hx)).comp P.continuous.continuousAt)
  refine tube_slab_restrict hs hp hstat hstable hor hv inter_subset_left ht ?_ ?_
  · intro x hx
    have hl := hh.continuousAt.eventually_lt (hc x hx.2.1) hx.2.2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (ht hx).2),
      hl.filter_mono nhdsWithin_le_nhds] with z hz hzv hzl
    exact ⟨hz, hzv.2, hzl⟩
  intro x hx hxt
  have hd : P x ∈ D := hx.2.2
  have hle : ⟪e,u (P x)⟫ ≤ ⟪e,x⟫ := le_of_not_gt fun h => hxt ⟨hx.1, hd, h⟩
  rcases hle.eq_or_lt with heq | hlt
  · have hux : u (P x) = x := by
      have h := white_projection_split he hi (u (P x))
      rw [(hg _ hd).2.1, heq, white_projection_split he hi x] at h
      exact (sub_left_inj.mp h).symm
    have him := (hg _ hd).2.2
    rw [hux] at him
    filter_upwards [him] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    intro h
    have hlt := h.2.2
    rw [(hg y hy).2.1] at hlt
    exact lt_irrefl _ hlt
  · have hl := (hc x hd).eventually_lt hh.continuousAt hlt
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with z hz
    exact fun h => hz.not_gt h.2.2

end RemovableSingularityLean.OneSidedCurvature
