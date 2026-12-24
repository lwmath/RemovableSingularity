/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A compact patch at the boundary hit

§4. The strict test height lies below the height
threshold. Thus the capped radius equals 4ρ at the hit. Take a
closed half disk in its rank patch and keep the original radius.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_survive_scale {δ J : ℝ} (hd : δ ∈ Ioo (0 : ℝ) (1 / 4)) (hJ : 0 < J) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ {ρ : ℝ}, ρ ∈ Ioc (0 : ℝ) ε →
      1 ≤ (ρ ^ 4) ^ (-δ) ∧ 2 * (ρ ^ 4) ^ (-δ) * ρ ^ 4 < ρ ^ 2 / J := by
  refine ⟨min 1 (1 / (4 * J)),⟨by positivity,min_le_left _ _⟩,?_⟩
  intro ρ hρ
  have hp := hρ.1
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hρ.2
  have hle : (ρ ^ 4) ^ (-δ) ≤ ρ⁻¹ := by
    rw [← Real.rpow_natCast_mul hp.le 4, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_ge hp h₁
    push_cast
    linarith [hd.2]
  refine ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
    (pow_le_one₀ hp.le h₁) (neg_nonpos.mpr hd.1.le),?_⟩
  calc
    _ ≤ 2 * ρ⁻¹ * ρ ^ 4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle zero_le_two) (by positivity)
    _ = 2 * ρ ^ 3 := by field_simp
    _ < _ := by
      rw [lt_div_iff₀ hJ]
      have h := (le_div_iff₀ (by positivity : 0 < 4 * J)).mp h₂
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ρ),sq_pos_of_pos hp]

theorem tube_wall_survive {S K : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {h : E3 → ℝ} {D D₀ : Set Plane} {d ρ b M J W : ℝ} {k : ℕ} {x : E3}
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hρ : 0 < ρ) (hb : b ∈ Ioc (0 : ℝ) (1 / 4)) (hM : 1 ≤ M) (hJ : M < J)
    (hW : 1 ≤ W) (hsmall : 2 * W * ρ ^ 4 < ρ ^ 2 / J) :
    let P := i.toContinuousLinearMap.adjoint
    let A' := tubeWallDomain S e P h d (4 * ρ) (ρ ^ 2 / J) D k
    let u := tubeWallLift S e P k
    (∀ y ∈ S, P y ∈ cthickening ρ D → h y ≤ M * ρ ^ 2 → y ∈ K) →
    (∀ y ∈ S, P y ∈ D → ρ ≤ cappedRadius S d y → h y ≤ ρ ^ 2 →
      tubeWallPatch S e P h d (ρ * b) M y) →
    (∀ z ∈ A' ∩ D₀, ∀ a : ℝ, W * h (u z) < a →
        ∃ y ∈ frontier A' ∩ D, h (u y) < a ∧ u y ∈ S ∧ P (u y) = y ∧
          tubeRank S e P (u y) = (k : ENat) + 1 ∧ 4 * ρ ≤ cappedRadius S d (u y) ∧
          h (u y) ≤ ρ ^ 2 / J ∧ (cappedRadius S d (u y) = 4 * ρ ∨ h (u y) = ρ ^ 2 / J)) →
    x ∈ S → P x ∈ D → P x ∈ D₀ → tubeRank S e P x = (k : ENat) + 1 →
    4 * ρ < cappedRadius S d x → 0 < h x → h x ≤ ρ ^ 4 →
    ∃ B : Set E3, IsCompact B ∧ B ⊆ {y ∈ S ∩ K | cappedRadius S d y < 6 * ρ} ∧
      (∃ z, ball z (ρ * b / 2) ⊆ P '' B) ∧
      ∀ y ∈ B, tubeRank S e P y = (k : ENat) + 1 ∧ h y ≤ M * (2 * W * h x) := by
  intro P A' u hcover hpatch hhit hx hxD hxD₀ hk hr hp hh
  have hW' := zero_lt_one.trans_le hW
  have hM' := zero_lt_one.trans_le hM
  have ht := (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * W by positivity)).trans_lt hsmall
  have hlt : h x < ρ ^ 2 / J :=
    (le_mul_of_one_le_left hp.le (by linarith : 1 ≤ 2 * W)).trans_lt ht
  have hx' : P x ∈ A' := ⟨hxD,x,hx,rfl,hk,hr,hlt⟩
  have hux : u (P x) = x := tube_wall_lift he hi hx hk
  obtain ⟨y,hy,hyh,hyS,hpy,hky,hry,_,heq⟩ := hhit (P x) ⟨hx',hxD₀⟩ (2 * W * h x)
    (by rw [hux]; linarith only [mul_pos hW' hp])
  have hd := heq.resolve_right (hyh.trans ht).ne
  have hle := (hyh.trans ht).le.trans (div_le_self (sq_nonneg _) (hM.trans hJ.le))
  obtain ⟨_,_,v,_,hv⟩ := hpatch (u y) hyS (hpy.symm ▸ hy.2) (by linarith) hle
  rw [hpy] at hv
  have hrad := mul_pos hρ hb.1
  have hinc : closedBall y (ρ * b / 2) ⊆ ball y (ρ * b) :=
    closedBall_subset_ball (half_lt_self hrad)
  have hc : ContinuousOn v (closedBall y (ρ * b / 2)) := fun z hz =>
    (hv z (hinc hz)).2.2.2.1.continuousAt.continuousWithinAt
  have hr' : ρ * b ≤ ρ := mul_le_of_le_one_right hρ.le (by linarith [hb.2])
  refine ⟨v '' closedBall y (ρ * b / 2),(isCompact_closedBall _ _).image_of_continuousOn hc,
    ?_,⟨y,?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hzS,hpz,_,_,_,_,hzd,hzh,_⟩ := hv z (hinc hz)
    have hzk : v z ∈ K := by
      refine hcover _ hzS ?_ (hzh.trans (mul_le_mul_of_nonneg_left hle hM'.le))
      rw [hpz]
      exact closedBall_subset_cthickening hy.2 ρ
        (mem_closedBall.mpr (by linarith only [hr',mem_closedBall.mp hz,hρ]))
    exact ⟨⟨hzS,hzk⟩,by linarith only [(abs_le.mp hzd).2,hd,mem_closedBall.mp hz,hr',hρ]⟩
  · intro z hz
    exact ⟨v z,⟨z,ball_subset_closedBall hz,rfl⟩,(hv z (hinc (ball_subset_closedBall hz))).2.1⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨_,_,_,_,_,hzk,_,hzh,_⟩ := hv z (hinc hz)
    exact ⟨hzk.trans hky,hzh.trans (mul_le_mul_of_nonneg_left hyh.le hM'.le)⟩


end RemovableSingularityLean.OneSidedCurvature
