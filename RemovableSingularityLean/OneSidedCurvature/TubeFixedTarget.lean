/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior

/-!
# Identifying the target graph of the lift

§6. Relative openness of the target graph propagates agreement
locally, and continuity preserves agreement at limits inside the disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0 : Plane) (1 / 2)

theorem tube_fixed_target {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {v b : Plane → ℝ} {a : ℝ} {P : Plane → Plane}
    (ha : 0 < a) (he : ‖e‖ = 1) (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : tubeWallUnit T c e a i v) (hp : ContinuousOn P D) (hb : ContinuousOn b D)
    (hm : ∀ x ∈ D, P x ∈ ball 0 1 ∧ c + a • (i (P x) + b x • e) ∈ T)
    (h0 : b 0 = v (P 0)) : ∀ x ∈ D, b x = v (P x) := by
  let G := fun z => c + a • (i z + v z • e)
  let F := fun x => c + a • (i (P x) + b x • e)
  let A := interior {x ∈ D | b x = v (P x)}
  have hsub : A ⊆ D := fun _ hx => (interior_subset hx).1
  have heq : EqOn b (v ∘ P) A := fun _ hx => (interior_subset hx).2
  have hopen (x : Plane) (hx : x ∈ D) (h : b x = v (P x)) : x ∈ A := by
    have hu := isOpen_ball.mem_nhds hx
    have hc : ContinuousAt F x := (continuousAt_const (y := c)).add
      ((continuousAt_const (y := a)).smul
        ((i.continuous.continuousAt.comp (hp.continuousAt hu)).add
          ((hb.continuousAt hu).smul (continuousAt_const (y := e)))))
    have ht : Tendsto F (𝓝 x) (𝓝[T] (G (P x))) := by
      rw [show G (P x) = F x by simp only [G,F,h]]
      refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
      filter_upwards [hu] with y hy using (hm y hy).2
    have hG : G '' ball 0 1 ∈ 𝓝[T] (G (P x)) := (hv.2.2 _ (hm x hx).1).2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hu,ht hG] with y hy hy'
    obtain ⟨z,_,hz⟩ := hy'
    have hh : i z + v z • e = i (P y) + b y • e :=
      smul_right_injective E3 ha.ne' (add_left_cancel hz)
    have hval := congrArg (inner ℝ e) hh
    have hor (w) : ⟪e,i w⟫ = 0 := (hi _).mpr ⟨w,rfl⟩
    simp only [inner_add_right,hor,real_inner_smul_right,real_inner_self_eq_norm_sq,
      he,one_pow,mul_one,zero_add] at hval
    rw [hval] at hh
    exact ⟨hy,hval.symm.trans (congrArg v (i.injective (add_right_cancel hh)))⟩
  have hvc : ContinuousOn v (ball 0 1) := fun z hz =>
    (hv.1 z hz).continuousAt.continuousWithinAt
  have hvp : ContinuousOn (v ∘ P) D := hvc.comp hp fun x hx => (hm x hx).1
  have hlim : EqOn b (v ∘ P) (closure A ∩ D) := heq.of_subset_closure
    (hb.mono inter_subset_right) (hvp.mono inter_subset_right)
    (subset_inter subset_closure hsub) inter_subset_left
  have hmem : (0 : Plane) ∈ D := mem_ball_self (half_pos zero_lt_one)
  have hall : D ⊆ A := (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset
    isOpen_interior ⟨0,hmem,hopen 0 hmem h0⟩ (fun x hx => hopen x hx.2 (hlim hx))
  exact fun _ hx => heq (hall hx)

end RemovableSingularityLean.OneSidedCurvature
