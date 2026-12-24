/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeFrameDifference
import RemovableSingularityLean.OneSidedCurvature.TubeNormalImplicit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Representing the target graph in the frame of the base

§6. On a quarter of the tangent disk the target is still
a C² graph with small slope in the new frame. Keep the point in
the original graph to identify its physical image.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set NormedSpace RemovalCriteria Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_frame_graph {m e : E3} {i j : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} {r : ℝ} (he : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hm : ‖m - e‖ ≤ 1 / 32)
    (hv : ∀ z ∈ ball 0 r, ContDiffAt ℝ 2 v z)
    (hd : ∀ z ∈ ball 0 r, ‖fderiv ℝ v z‖ ≤ 1 / 32)
    (hr : 0 < r) (hv0 : v 0 = 0) (hn : ‖m‖ = 1)
    (hj : ∀ w, ⟪m,w⟫ = 0 ↔ ∃ z, j z = w) :
    ∃ b : Plane → ℝ, b 0 = 0 ∧ ∀ x ∈ ball 0 (r / 4),
      ContDiffAt ℝ 2 b x ∧ ‖fderiv ℝ b x‖ ≤ 1 / 12 ∧
      ∃ z ∈ ball 0 r, i x + b x • e = j z + v z • m := by
  let P := j.toContinuousLinearMap.adjoint
  let Z := fun p : Plane × ℝ => i p.1 + p.2 • e
  let R := fun p => ⟪m,Z p⟫ - v (P (Z p))
  have sol (x) (hx : x ∈ ball (0:Plane) (r / 4)) :=
    tube_frame_root (j := j) hr he hm hv0 hv hd (i x) ((hi _).mpr ⟨x,rfl⟩)
      (by rw [i.norm_map]; exact mem_ball_zero_iff.mp hx)
  choose! b hb hball hroot using sol
  have lip : LipschitzOnWith ⟨1 / 12, by norm_num⟩ b (ball 0 (r / 4)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq,dist_eq_norm]
    exact tube_frame_difference (j := j) he hi hm hv hd (hball x hx) (hball y hy) (hroot x hx) (hroot y hy)
  refine ⟨b,?_,?_⟩
  · have h := hb 0 (mem_ball_self (by linarith only [hr]))
    simpa using h
  intro x hx
  let p := (x,b x)
  have hz : P (Z p) ∈ ball 0 r := hball x hx
  have hzero : R p = 0 := hroot x hx
  refine ⟨?_,norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) lip,P (Z p),hz,?_⟩
  · have hZ : ContDiffAt ℝ 2 Z p :=
      (i.toContinuousLinearMap.contDiff.contDiffAt.comp p contDiffAt_fst).add
        (contDiffAt_snd.smul contDiffAt_const)
    have hP := P.contDiff.contDiffAt.comp p hZ
    have hR : ContDiffAt ℝ 2 R p :=
      ((innerSL ℝ m).contDiff.contDiffAt.comp p hZ).sub ((hv _ hz).comp p hP)
    let d := fderiv ℝ v (P (Z p)) (P e)
    have hd' : d ≤ 1 / 32 := by
      have hh : ‖P e‖ ≤ 1 := by
        simpa [P,he] using (white_projection_lipschitz j).dist_le_mul e 0
      have H : ‖d‖ ≤ 1 / 32 * ‖P e‖ :=
        (fderiv ℝ v _).le_of_opNorm_le (hd _ hz) (P e)
      rw [Real.norm_eq_abs] at H
      linarith only [H,hh,le_abs_self d]
    have hn' : ⟪m,e⟫ - d ≠ 0 := by
      have h := (abs_real_inner_le_norm (m - e) e).trans
        (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
      rw [inner_sub_left,real_inner_self_eq_norm_sq,he] at h
      linarith only [(abs_le.mp h).1,hd']
    have hdz : HasDerivAt (fun s => Z (x,s)) e (b x) := by
      simpa only [Z,one_smul] using
        (((hasDerivAt_id' (b x)).smul_const e).const_add (i x))
    have hdr : HasDerivAt (fun s => R (x,s)) (⟪m,e⟫ - d) (b x) :=
      ((innerSL ℝ m).hasFDerivAt.comp_hasDerivAt (b x) hdz).sub
        (((hv _ hz).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (b x)
          (P.hasFDerivAt.comp_hasDerivAt (b x) hdz))
    refine tube_normal_implicit (by decide) hR hzero ?_ hn' hdr
    have hf : ContinuousAt (Prod.fst : Plane × ℝ → Plane) p := continuousAt_fst
    filter_upwards [hf.eventually (isOpen_ball.eventually_mem hx),
      hP.continuousAt.eventually (isOpen_ball.eventually_mem hz)] with q hq hq'
    intro h
    have H := tube_frame_difference (j := j) he hi hm hv hd (x := q.1) (s := q.2) hq' (hball q.1 hq) h (hroot q.1 hq)
    simpa [sub_eq_zero] using H
  · change Z p = _
    rw [show j (P (Z p)) = _ from white_projection_split hn hj (Z p),
      show ⟪m,Z p⟫ = _ from sub_eq_zero.mp hzero,sub_add_cancel]

end RemovableSingularityLean.OneSidedCurvature
