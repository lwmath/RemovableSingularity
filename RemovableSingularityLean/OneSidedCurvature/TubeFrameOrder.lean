/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior

/-!
# Ordering two graphs in a common frame

§6. Relative openness in the same surface makes equality of
the two graphs persist locally. Thus the strict order at the center
persists on the connected disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_frame_order {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v : Plane → ℝ} {a : ℝ} (ha : 0 < a) (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : tubeWallUnit T c e a i u) (hv : tubeWallUnit T c e a i v)
    (h0 : u 0 < v 0) : ∀ z ∈ ball 0 1, u z < v z := by
  let G := fun z => c + a • (i z + u z • e)
  let H := fun z => c + a • (i z + v z • e)
  have heq {z : Plane} (hz : z ∈ ball 0 1) (h : u z = v z) : u =ᶠ[𝓝 z] v := by
    have hc : ContinuousAt H z := (continuousAt_const (y := c)).add
      ((continuousAt_const (y := a)).smul (i.continuous.continuousAt.add
        ((hv.1 z hz).continuousAt.smul (continuousAt_const (y := e)))))
    have ht : Tendsto H (𝓝 z) (𝓝[T] (G z)) := by
      rw [show G z = H z by simp only [G,H,h]]
      refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (hv.2.2 y hy).1
    have hG : G '' ball 0 1 ∈ 𝓝[T] (G z) := (hu.2.2 z hz).2
    filter_upwards [ht hG] with y hy
    obtain ⟨x,_,hxy⟩ := hy
    have hh : i x + u x • e = i y + v y • e :=
      smul_right_injective E3 ha.ne' (add_left_cancel hxy)
    have hval := congrArg (inner ℝ e) hh
    have hor (w) : ⟪e,i w⟫ = 0 := (hi _).mpr ⟨w,rfl⟩
    simp only [inner_add_right,hor,real_inner_smul_right,real_inner_self_eq_norm_sq,
      he,one_pow,mul_one,zero_add] at hval
    rw [hval] at hh
    exact (i.injective (add_right_cancel hh)) ▸ hval
  let A := interior {z | u z < v z}
  have hA (z) : z ∈ A ↔ ∀ᶠ y in 𝓝 z, u y < v y := mem_interior_iff_mem_nhds
  have hopen (z) (hz : z ∈ ball 0 1) (h : u z < v z) : z ∈ A :=
    (hA z).mpr ((hu.1 z hz).continuousAt.eventually_lt (hv.1 z hz).continuousAt h)
  suffices Hsub : ball (0 : Plane) 1 ⊆ A from
    fun z hz => ((hA z).mp (Hsub hz)).self_of_nhds
  have hmem : (0 : Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  refine (convex_ball (0 : Plane) 1).isPreconnected.subset_of_closure_inter_subset
    isOpen_interior ⟨0,hmem,hopen 0 hmem h0⟩ ?_
  rintro z ⟨hz,hz'⟩
  apply hopen z hz'
  by_contra! h
  have hn : ∀ᶠ y in 𝓝 z, v y ≤ u y := by
    rcases h.eq_or_lt with h|h
    · exact (heq hz' h.symm).mono fun _ hy => hy.ge
    exact ((hv.1 z hz').continuousAt.eventually_lt (hu.1 z hz').continuousAt h).mono
      fun _ hy => hy.le
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hz _ hn
  exact hy.not_gt ((hA y).mp hy').self_of_nhds

end RemovableSingularityLean.OneSidedCurvature
