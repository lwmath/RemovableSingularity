/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallRegular
import RemovableSingularityLean.OneSidedCurvature.TubeSideDomain
import RemovableSingularityLean.OneSidedCurvature.TubeSideMargin
import RemovableSingularityLean.OneSidedCurvature.TubeSideNormal
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform one-sided graphs above a disk

§4. Construct the compact window
from the low part of the tube. Its width is fixed before the graph. The
separation over interior disks permits extending properness to the
bottom face, so the ambient covering also gives the normals there.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

open RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_side_wall (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {b r A Δ : ℝ} (hb₀ : 0 < b) (hr : 0 < r) (hA : 0 < A) (hΔ : 0 < Δ) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ δ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (Function.uncurry F) (x,n)‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) →
    ∀ {s : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {p q : Plane} {e : E3} {w : E3 → ℝ},
    dist q p + r + Δ ≤ s → ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
    (∀ z ∈ ball p s, ContDiffAt ℝ 2 w (i z)) →
    (∀ z ∈ ball p s, ‖fderiv ℝ w (i z)‖ ≤ 1) →
    (∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ w) (i z)‖ ≤ L) →
    let P := i.toContinuousLinearMap.adjoint
    let h := graphHeight e w
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < A}
    let V := U ∩ {y | 0 < h y}
    U ⊆ ball 0 (1/4) → stationary F {y ∈ U | h y = 0} U →
    ∀ {S : Set E3} {τ : ℝ},
      embedded_surface S → proper_in S V → stationary F S V → stable F S V →
      (∀ R ∈ Ioo (0 : ℝ) s, ∀ x ∈ closure S, P x ∈ closedBall p R → h x ≠ 0) →
      τ ∈ Ioc (0 : ℝ) t → μ S ≤ E (τ ^ (-b)) →
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ →
      let S₀ := {z ∈ U | h z = 0}
      let a := i (P x)
      ∃ v v₀ : Plane → ℝ,
        let g := fun y => a + d • (i y + v y • e)
        tubeWallUnit S a e d i v ∧ tubeWallUnit S₀ a e d i v₀ ∧ g 0 = x ∧
        (∀ y ∈ ball 0 1, d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) ∧
        ∀ (s γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
          τ ≤ (δ s γ ε).val → tubeWallSmall (v - v₀) s.val γ.val ε.val := by
  let H := min (Δ/3) (A/5)
  have hH : 0 < H := lt_min (by positivity) (by positivity)
  obtain ⟨t,ht,d,hdr,C,hC,δ,hreg⟩ := tube_wall_regular
    hN hW hΛ hl hL hb₀ hH hr hH hH
  refine ⟨min t (1/2),⟨lt_min ht.1 (by norm_num),(min_le_left _ _).trans ht.2⟩,
    d,hdr,C,hC,δ,?_⟩
  intro F hb hh hf hell hu₃
    s i p q e w hrs he hi hw hd hm P h U V hu href
  have hs : 0 < s := (add_pos_of_nonneg_of_pos dist_nonneg hr).trans_le ((le_add_of_nonneg_right hΔ.le).trans hrs)
  obtain ⟨ho,hsc,hfoot⟩ := tube_side_domain he hi hs hA hw
  have hH₁ : dist q p + r + 3*H ≤ s := by
    linarith only [hrs,show H ≤ Δ/3 from min_le_left _ _]
  have hH₂ : 5*H ≤ A := by linarith only [show H ≤ A/5 from min_le_right _ _]
  let T := {y ∈ U | |h y| ≤ H}
  obtain ⟨K,hk,hth,hk'⟩ := tube_side_margin (S := T) he hi hw hd hH hH₁ hH₂
    (fun _ hy => hy.1) hu (fun _ hy => hy.2)
  have hu' : U ⊆ closedBall 0 (1/2) :=
    hu.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have htop (z) (hz : z ∈ U) : h z < 1 / 2 := by
    have hz' := mem_ball_zero_iff.mp (hu (hfoot z hz))
    have hj := norm_sub_le (z + (-h z) • e) z
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_neg,he,mul_one] at hj
    linarith only [le_abs_self (h z),hj,hz',mem_ball_zero_iff.mp (hu hz)]
  have hw' (z) (hz : z ∈ U) : ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e) := by
    rw [← white_projection_split he hi z]
    exact hw _ hz.1
  have hd' (z) (hz : z ∈ U) : ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1 := by
    rw [← white_projection_split he hi z]
    exact hd _ hz.1
  have hm' (z) (hz : z ∈ U) : ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L := by
    rw [← white_projection_split he hi z]
    exact hm _ hz.1
  have hc : ContinuousOn h U := fun z hz =>
    (graphHeight_jet_bounds he (hw' z hz) (hd' z hz) (hm' z hz)).1.continuousAt.continuousWithinAt
  intro S τ hS hp hstat hstable hmiss hτ hμ
  have havoid (x) (hx : x ∈ closure S ∩ U) : h x ≠ 0 := by
    obtain ⟨R,hR,hR'⟩ := exists_between (mem_ball.mp hx.2.1)
    exact hmiss R ⟨dist_nonneg.trans_lt hR,hR'⟩ x hx.1 (mem_closedBall.mpr hR.le)
  obtain ⟨hpr,_,_⟩ := weight_lower_face ho hc hp havoid hstat hstable
  obtain ⟨N,_,hN,hn⟩ := tube_side_normal hS hpr ho
  have hstage : tubeWallStage F S U e h :=
    ⟨href,hS,hp,havoid,hstat,hstable,
      fun _ _ _ _ => ⟨N,hN.mono inter_subset_left,fun y hy => hn y hy.1⟩,
      fun y hy => hfoot y (hpr.1 hy)⟩
  obtain ⟨ht',ht''⟩ := le_min_iff.mp hτ.2
  refine hreg hb hh hf hell hu₃ (i := i) (q := q) ho hu' hk hth he hi hw' hd' hm' hstage le_rfl
    (fun y hy => (htop y hy).trans (by norm_num)) ?_ ?_ ⟨hτ.1,ht'⟩ hμ
  · intro y hy
    linarith only [htop y (hpr.1 hy),ht'']
  · intro y hy hpy hlow
    apply hk' y
    · exact ⟨hpr.1 hy,by rw [abs_of_pos (show 0 < h y from (hp.1 hy).2)]; exact hlow⟩
    exact mem_ball.mpr ((dist_triangle (P y) q p).trans_lt
      (by linarith only [mem_ball.mp hpy]))

end RemovableSingularityLean.OneSidedCurvature
