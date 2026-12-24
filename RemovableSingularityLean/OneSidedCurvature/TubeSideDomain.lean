/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteLift
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# The tube over a graph is simply connected

§2 and §4. Orthogonal projection and signed graph height
identify the tube with a disk times an interval. Removing the signed
height leaves the projection unchanged.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology RemovalCriteria
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_domain {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {s a : ℝ} {e : E3} {w : E3 → ℝ}
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hs : 0 < s) (ha : 0 < a) (hw : ∀ z ∈ ball p s, ContDiffAt ℝ 2 w (i z)) :
    let P := i.toContinuousLinearMap.adjoint
    let U := {x : E3 | P x ∈ ball p s ∧ |graphHeight e w x| < a}
    IsOpen U ∧ SimplyConnectedSpace U ∧ ∀ x ∈ U, x + (-graphHeight e w x) • e ∈ U := by
  intro P U
  have hp (x : E3) : i (P x) = x - ⟪e,x⟫ • e := white_projection_split he hi x
  have hPe : P e = 0 := by
    apply i.injective
    rw [hp, map_zero, real_inner_self_eq_norm_sq, he, one_pow, one_smul, sub_self]
  have hi' (z : Plane) : ⟪e,i z⟫ = 0 := (hi _).mpr ⟨z,rfl⟩
  have hPi (z : Plane) : P (i z) = z := by
    apply i.injective
    rw [hp, hi', zero_smul, sub_zero]
  have hh (x : E3) : graphHeight e w x = ⟪e,x⟫ - w (i (P x)) := by
    rw [hp, graphHeight]
  have hc (x : E3) (hx : P x ∈ ball p s) : ContinuousAt (graphHeight e w) x := by
    rw [funext hh]
    have h' : ContinuousAt (fun y => i (P y)) x :=
      (i.continuous.comp P.continuous).continuousAt
    exact (innerSL ℝ e).continuous.continuousAt.sub
      ((hw (P x) hx).continuousAt.comp (f := fun y => i (P y)) h')
  refine ⟨?_,?_,?_⟩
  · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [P.continuous.continuousAt.eventually (isOpen_ball.eventually_mem hx.1),
      (hc x hx.1).abs.eventually (gt_mem_nhds hx.2)] with y hy hy'
    exact ⟨hy,hy'⟩
  · let V := ball p s ×ˢ Ioo (-a) a
    let F : E3 → Plane × ℝ := fun x => (P x,graphHeight e w x)
    let G : Plane × ℝ → E3 := fun y => i y.1 + (w (i y.1) + y.2) • e
    have hFG (y) : F (G y) = y := by
      apply Prod.ext
      · change P (G y) = y.1
        unfold G
        rw [map_add, hPi, map_smul, hPe, smul_zero, add_zero]
      change graphHeight e w (G y) = y.2
      unfold G
      rw [graphHeight_translate he, hh, hi', hPi, zero_sub, neg_add_cancel_left]
    have hGF (x) : G (F x) = x := by
      change i (P x) + (w (i (P x)) + graphHeight e w x) • e = x
      rw [hh, add_sub_cancel, hp, sub_add_cancel]
    have hF (x) : F x ∈ V ↔ x ∈ U := by
      change P x ∈ ball p s ∧ graphHeight e w x ∈ Ioo (-a) a ↔
        P x ∈ ball p s ∧ |graphHeight e w x| < a
      rw [abs_lt]
      rfl
    have hUV : MapsTo F U V := fun x hx => (hF x).mpr hx
    have hVU : MapsTo G V U := fun y hy => (hF (G y)).mp (by rwa [hFG])
    have hcF : ContinuousOn F U := fun x hx =>
      (P.continuous.continuousAt.prodMk (hc x hx.1)).continuousWithinAt
    have hcG : ContinuousOn G V := by
      intro y hy
      have hi'' : ContinuousAt (fun z : Plane × ℝ => i z.1) y :=
        (i.continuous.comp continuous_fst).continuousAt
      have hw' : ContinuousAt (fun z : Plane × ℝ => w (i z.1)) y :=
        (hw y.1 hy.1).continuousAt.comp (f := fun z : Plane × ℝ => i z.1) hi''
      exact (hi''.add ((hw'.add continuousAt_snd).smul continuousAt_const)).continuousWithinAt
    let H : U ≃ₜ V :=
      { toFun := hUV.restrict F U V
        invFun := hVU.restrict G V U
        left_inv := fun x => Subtype.ext (hGF x)
        right_inv := fun y => Subtype.ext (hFG y)
        continuous_toFun := hcF.mapsToRestrict hUV
        continuous_invFun := hcG.mapsToRestrict hVU }
    have hv : Convex ℝ V := (convex_ball _ _).prod (convex_Ioo _ _)
    have : ContractibleSpace V := hv.contractibleSpace
      ⟨(p,0),mem_ball_self hs,neg_lt_zero.mpr ha,ha⟩
    have : ContractibleSpace U := H.contractibleSpace
    infer_instance
  intro x hx
  constructor
  · rw [map_add, map_smul, hPe, smul_zero, add_zero]
    exact hx.1
  rw [graphHeight_translate he, add_neg_cancel, abs_zero]
  exact ha

end RemovableSingularityLean.OneSidedCurvature
