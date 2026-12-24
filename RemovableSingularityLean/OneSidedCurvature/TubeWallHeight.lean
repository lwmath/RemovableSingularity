/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeBallTilt
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.TangentScale
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.OneSidedCurvature.TubeWallDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Height controls tilt at the capped curvature radius

§4. Descend along the negative tangential
gradient in the uniform tangent chart. Taylor estimates on the
graph and the ambient height give the squared tilt bound even
when the height equals its minimum.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem wall_absorb {ρ L A g h m : ℝ} (hr : 0 < ρ) (hA : 0 < A)
    (hl : 2 * (32 + 4 * L) ≤ A)
    (hd : m ≤ h + -(ρ / A) * g ^ 2 + ((32 + 4 * L) / ρ) * (ρ / A * g) ^ 2) :
    ρ * g ^ 2 ≤ 2 * A * (h - m) := by
  have hb : ((32 + 4 * L) / ρ) * (ρ / A * g) ^ 2 ≤ (ρ / A * g ^ 2) / 2 := by
    have ht := mul_le_mul_of_nonneg_right hl (mul_nonneg hr.le (sq_nonneg g))
    field_simp
    linarith only [ht,mul_le_mul_of_nonneg_right hl (sq_nonneg g)]
  have he : ρ / A * g ^ 2 ≤ 2 * (h - m) := by linarith only [hd,hb]
  rw [div_mul_eq_mul_div,div_le_iff₀ hA] at he
  linarith only [he]

theorem tube_wall_height {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {d ρ m : ℝ},
      ‖e‖ = 1 → (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → x ∈ S → closedBall x ρ ⊆ U →
      ρ ∈ Ioc (0 : ℝ) 1 → 0 < d → ρ ≤ cappedRadius S d x →
      (∀ y ∈ S, y ∈ ball x ρ → m ≤ graphHeight e w y) →
      ρ * tubeTilt S e w x ^ 2 ≤ C * (graphHeight e w x - m) := by
  let A := 2048 + 8 * L
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2 * A,by positivity,?_⟩
  intro S U e x w d ρ m he hw hd hm hs hp hx hxu hρ hcap hr hmin
  have hr' := hρ.1
  let K := S ∩ closedBall x ρ
  have hk : IsCompact K := hp.isCompact_inter (isCompact_closedBall _ _) hxu
  have hhalf := half_pos hr'
  have hnear (z) (hz : z ∈ S) (hz' : intrinsicEDist S x z < E (ρ / 2)) : z ∈ K := by
    have hu := (edist_le_intrinsicEDist _ _ _).trans_lt hz'
    rw [edist_dist,dist_comm,ENNReal.ofReal_lt_ofReal_iff hhalf] at hu
    exact ⟨hz,mem_closedBall.mpr (hu.le.trans (half_le_self hr'.le))⟩
  have hcurv (z) (hz : z ∈ S) (hz' : intrinsicEDist S x z < E (ρ / 2)) :
      ρ / 2 * gapBaseCurvature S z ≤ 1 := by
    have hκ := gapBaseCurvature_le_of_intrinsicEDist_le_half hs hcap hx hz
      (hz'.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hr])))
    refine (mul_le_mul_of_nonneg_left (hκ.trans
      (div_le_div_of_nonneg_left zero_le_two hr' hr)) hhalf.le).trans_eq ?_
    field_simp
  obtain ⟨i,u,hg⟩ := exists_uniform_tangent_disk hs hx hk inter_subset_left hhalf
    ((half_le_self hr'.le).trans hρ.2) zero_le_one hnear hcurv
  let h := graphHeight e w
  let v := gapBaseGradient S h x
  let n := gapBaseNormal S x x
  have hj (z) (hz : z ∈ U) := graphHeight_jet_bounds he (hw z hz) (hd z hz) (hm z hz)
  have hdx : ‖fderiv ℝ h x‖ ≤ 2 := (hj x (hp.1 hx)).2.1
  have hgv : v = gradient h x - ⟪n,gradient h x⟫ • n := by
    obtain ⟨g,hg',heq⟩ := exists_tangent_equation hs hx
    rw [show v = gapBaseGradient S h x from rfl,
      higher_gradient_local hs hx hg' ((hj x (hp.1 hx)).1.differentiableAt (by decide)),← heq]
  have hv : ⟪n,v⟫ = 0 := by
    have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx
    rw [hgv,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,
      one_pow,mul_one,sub_self]
  have hsq : fderiv ℝ h x v = ‖v‖ ^ 2 := by
    rw [← inner_gradient_left,← real_inner_self_eq_norm_sq]
    have h' := congrArg (fun z => ⟪z,v⟫) hgv
    simp only [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero] at h'
    exact h'.symm
  have hv₂ : ‖v‖ ≤ 2 := by
    have hu := (fderiv ℝ h x).le_of_opNorm_le hdx v
    rw [hsq,Real.norm_of_nonneg (sq_nonneg _)] at hu
    nlinarith only [hu]
  obtain ⟨P,_,hP,_⟩ := hg.2.2.2.2.2.2.2
  have hpv := hP v
  rw [hv,zero_smul,add_zero] at hpv
  let a := (-(ρ / A)) • P v
  have hna : ‖a‖ = ρ / A * ‖v‖ := by
    unfold a
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity),← i.norm_map (P v),hpv]
  have ha : ‖a‖ < ρ / 512 := by
    rw [hna,div_mul_eq_mul_div,div_lt_div_iff₀ hA (by norm_num : (0 : ℝ) < 512)]
    have hbig : ‖v‖ * 512 < A := by unfold A; linarith only [hL,hv₂]
    linarith only [mul_lt_mul_of_pos_left hbig hr']
  have hdes := tube_wall_descent hL hρ hg
    (fun z hz => (hj z (hxu (ball_subset_closedBall hz))).1)
    (fun z hz => (hj z (hxu (ball_subset_closedBall hz))).2.2) hdx hmin a ha
  have hdir : fderiv ℝ h x (i a) = -(ρ / A) * ‖v‖ ^ 2 := by
    unfold a
    rw [map_smul,hpv,map_smul,hsq,smul_eq_mul]
  rw [hdir,hna] at hdes
  have hh := wall_absorb hr' hA (by unfold A; linarith only [hL] : 2 * (32 + 4 * L) ≤ A) hdes
  have hge := (tube_height_jet he hw hd hm (hp.1 hx)).2.1.1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hr'.le) hh
  unfold tubeTilt
  exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _) hge) 2


end RemovableSingularityLean.OneSidedCurvature
