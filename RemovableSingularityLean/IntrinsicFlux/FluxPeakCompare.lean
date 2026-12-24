/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPeakCenter
import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import RemovableSingularityLean.RemovalCriteria.WhiteLift
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature on the normalized graph and its projection

§5. The same projection of norm one works on the entire
graph. Its scale is t on the parameter plane. Only at the horizontal
center do we need curvature bounded above by the Hessian.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

theorem flux_peak_compare {S : Set E3} {p n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {t R : ℝ} (hs : embedded_surface S) (ht : 0 < t) (hR : 0 < R)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : u 0 = 0) (hd : D u 0 = 0)
    (hc : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y)
    (hb : ∀ y ∈ ball 0 R, ‖D u y‖ ≤ 1) :
    let X := fun y => p + t • (i y + u y • n)
    (∀ y ∈ ball 0 R, X y ∈ S ∧ X '' ball 0 R ∈ 𝓝[S] (X y)) →
    t * gapBaseCurvature S p ≤ 2 * ‖D (D u) 0‖ ∧
    ∃ Q : E3 → Plane, LipschitzWith 1 Q ∧ ∀ y ∈ ball 0 R,
      Q (X y) = t • y ∧ ‖D (D u) y‖ ≤ 27 * (t * gapBaseCurvature S (X y)) := by
  intro X hx
  let G := fun y => i y + u y • n
  let P := i.toContinuousLinearMap.adjoint
  let A := fun z : E3 => p + t • z
  have hT := embedded_surface_dilation (p := p) ht hs
  have hG : G 0 = 0 := by simp [G,hu]
  have h0 : (0:Plane) ∈ ball 0 R := mem_ball_self hR
  have hproj (y : Plane) : P (G y) = y := by
    apply i.injective
    rw [show i (P (G y)) = _ from white_projection_split hn hi (G y)]
    have hi' : ⟪n,i y⟫ = 0 := (hi _).mpr ⟨y,rfl⟩
    simp [G,inner_add_right,hi',real_inner_smul_right,hn]
  have hnear (y) (hy : y ∈ ball (0:Plane) R) :
      ∀ᶠ z in 𝓝 y, G z ∈ A ⁻¹' S ∧ P (G z) = z :=
    (isOpen_ball.eventually_mem hy).mono fun z hz => ⟨(hx z hz).1,hproj z⟩
  have hinv : ∀ᶠ z in 𝓝 (0:E3), z ∈ A ⁻¹' S → G (P z) = z := by
    have hA : Continuous A := continuous_const.add (continuous_id.const_smul t)
    have hzero : X 0 = A 0 := congrArg A hG
    have hmem := (hx 0 h0).2
    rw [hzero] at hmem
    filter_upwards [(hA.tendsto 0).eventually (mem_nhdsWithin_iff_eventually.mp hmem)] with z hz h
    obtain ⟨y,_,he⟩ := hz h
    have he' : G y = z := smul_right_injective E3 ht.ne' (add_left_cancel he)
    rw [← he',hproj]
  constructor
  · have h := flux_peak_center hT hn hi (hc 0 h0) hu hd (hnear 0 h0) hinv
    have hm : A 0 ∈ S := by simpa only [hG] using (show A (G 0) ∈ S from (hx 0 h0).1)
    rw [gapBaseCurvature_dilation ht hs hm] at h
    simpa only [smul_zero,add_zero] using h
  refine ⟨fun z => P (z-p),?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_right] using (white_projection_lipschitz i).dist_le_mul (x-p) (y-p)
  intro y hy
  constructor
  · change P (p + t • G y - p) = t • y
    rw [add_sub_cancel_left,map_smul,hproj]
  have hm : A (G y) ∈ S := (hx y hy).1
  have he := gapBaseCurvature_dilation ht hs hm
  have hnn := gapBaseCurvature_nonneg S (X y)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun b hb' => ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun c hc' => ?_
  rw [Real.norm_eq_abs]
  exact (white_hessian_le_curvature hT hn hi (hc y hy) ((hb y hy).trans (by norm_num))
    ((hnear y hy).mono fun _ hz => hz.1) hb' hc').trans_eq (congrArg (27 * ·) he)

end RemovableSingularityLean.IntrinsicFlux
