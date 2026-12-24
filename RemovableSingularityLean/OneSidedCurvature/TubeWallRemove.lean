/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallRemainder
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabClosed
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabRestrict

/-!
# Restricting the surface after removal of complete graphs

Each removed section is a local inverse of the projection on the
original surface. Its full image lies in the removed set. Hence the
finite-area closedness argument applies to the removed set itself.
The residual surface inherits the variation tests in the smaller tube.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory RemovalCriteria
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure E3

theorem tube_wall_removed (S : Set E3) (P : E3 → Plane) (h : E3 → ℝ) (D : Set Plane) (Z : ℝ) :
    let A := tubeWallRemoved S P h D Z
    A ⊆ S ∧ A = tubeSlabWhole A P D ∧
      (∀ x ∈ A, ∃ u : Plane → E3, ∀ᶠ z in 𝓝[S] x, u (P z) = z) ∧
      ∀ x ∈ A, A ∈ 𝓝[S] x := by
  intro A
  have hsub : A ⊆ S := by
    rintro x ⟨hx, u, he, hu⟩
    exact he ▸ (hu _ hx).1
  have hsec (x) (hx : x ∈ A) :
      x ∈ tubeSlabWhole A P D ∧ (∃ u : Plane → E3, ∀ᶠ z in 𝓝[S] x, u (P z) = z) ∧
        A ∈ 𝓝[S] x := by
    obtain ⟨hpx, u, he, hu⟩ := hx
    have him : u '' D ⊆ A := by
      rintro _ ⟨y, hy, rfl⟩
      have hp := (hu y hy).2.1
      exact ⟨by rwa [hp], u, by rw [hp], hu⟩
    have hnb := (hu _ hpx).2.2.1
    rw [he] at hnb
    refine ⟨⟨hpx, u, he, ?_, ?_⟩, ⟨u, ?_⟩, mem_of_superset hnb him⟩
    · exact fun y hy => (hu y hy).2.2.2.1.continuousAt.continuousWithinAt
    · exact fun y hy => ⟨him (mem_image_of_mem u hy), (hu y hy).2.1⟩
    filter_upwards [hnb] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [(hu y hy).2.1]
  refine ⟨hsub, Subset.antisymm (fun x hx => (hsec x hx).1) ?_,
    fun x hx => (hsec x hx).2.1, fun x hx => (hsec x hx).2.2⟩
  rintro x ⟨hx, u, he, _, hu⟩
  exact he ▸ (hu _ hx).1

theorem tube_wall_remove {S U : Set E3} {F : E3 → E3 → ℝ} {P : E3 → Plane}
    {h : E3 → ℝ} {p : Plane} {R Z : ℝ} (ho : IsOpen U)
    (hs : embedded_surface S) (hp : proper_in S U)
    (hstat : stationary F S U) (hstable : stable F S U)
    (hor : ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧ ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hP : LipschitzWith 1 P) (hh : ContinuousOn h U) (hR : 0 < R) (hμ : μ S < ⊤) :
    let D := ball p R
    let T := tubeWallRemainder S P h D Z
    let V := U ∩ P ⁻¹' D ∩ {y | h y < Z}
    (∀ x ∈ T, T ∈ 𝓝[S] x) ∧
    embedded_surface T ∧ proper_in T V ∧ stationary F T V ∧ stable F T V ∧
    ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
      ∃ N : E3 → E3, ContinuousOn N (T ∩ W) ∧ ∀ y ∈ T ∩ W, euclideanUnitNormal T y (N y) := by
  intro D T V
  let A := tubeWallRemoved S P h D Z
  obtain ⟨hsub, heq, hloc, hopen⟩ := tube_wall_removed S P h D Z
  have hloc' : ∀ x ∈ A, ∃ u : Plane → E3, ∀ᶠ z in 𝓝[A] x, u (P z) = z := by
    intro x hx
    obtain ⟨u, hu⟩ := hloc x hx
    exact ⟨u, hu.filter_mono (nhdsWithin_mono _ hsub)⟩
  have hc := (tube_slab_closed (p := p) hP.continuous hP hloc' hR
    ((measure_mono hsub).trans_lt hμ)).2
  rw [← heq] at hc
  have hv : IsOpen V := (hh.mono inter_subset_left).isOpen_inter_preimage
    (ho.inter (isOpen_ball.preimage hP.continuous)) isOpen_Iio
  have ht : T ⊆ S ∩ V := fun _ h => ⟨h.1.1, ⟨hp.1 h.1.1, h.1.2.1⟩, h.1.2.2⟩
  have hto (x) (hx : x ∈ T) : T ∈ 𝓝[S] x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (ht hx).2),
      mem_nhdsWithin_of_mem_nhds (hc x hx.1.2.1 hx.2)] with y hy hyv hy'
    exact ⟨⟨hy, hyv.1.2, hyv.2⟩, hy'⟩
  have hvu : V ⊆ U := fun _ h => h.1.1
  refine ⟨hto, tube_slab_restrict hs hp hstat hstable hor hv hvu ht hto ?_⟩
  intro x hx hxt
  have hxA : x ∈ A := by
    by_contra hn
    exact hxt ⟨⟨hx.1, hx.2.1.2, hx.2.2⟩, hn⟩
  exact mem_of_superset (hopen x hxA) fun _ hy hyt => hyt.2 hy

end RemovableSingularityLean.OneSidedCurvature
