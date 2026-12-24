/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDomain
import Mathlib.Tactic.Linarith

/-!
# An excluded disk for the stricter rank domain

§4. A connected base set meeting the stricter domain
but not contained in the larger one meets the latter's frontier.
At the frontier a lift saturates either the radius or the height
bound. Rank uniqueness identifies any competing lift with the local
section, on which that bound excludes the stricter conditions.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_hole {S : Set E3} {e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {h : E3 → ℝ} {d ρ r C Λ : ℝ} {D D₀ : Set Plane} {k : ℕ}
    (he : ‖e‖ = 1) (hi : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v)
    (hρ : 0 < ρ) (hr : r ∈ Ioc (0 : ℝ) ρ) (hC : 1 ≤ C) (hΛ : C < Λ) :
    let P := i.toContinuousLinearMap.adjoint
    let A := tubeWallDomain S e P h d (2 * ρ) (ρ ^ 2) D k
    let A' := tubeWallDomain S e P h d (4 * ρ) (ρ ^ 2 / Λ) D k
    IsOpen A →
    (∀ y ∈ closure A ∩ D, ∃ x ∈ S, P x = y ∧
      tubeRank S e P x = (k : ENat) + 1 ∧ 2 * ρ ≤ cappedRadius S d x ∧ h x ≤ ρ ^ 2 ∧
      (y ∈ frontier A → cappedRadius S d x = 2 * ρ ∨ h x = ρ ^ 2)) →
    (∀ x ∈ S, P x ∈ D → 2 * ρ ≤ cappedRadius S d x → h x ≤ ρ ^ 2 →
      tubeWallPatch S e P h d r C x) →
    IsPreconnected D₀ → (∀ y ∈ D₀, ball y r ⊆ D) →
    ¬ D₀ ⊆ A → (A' ∩ D₀).Nonempty →
    ∃ y ∈ D₀, y ∈ frontier A ∧ ball y r ⊆ D ∧ Disjoint (ball y r) A' := by
  intro P A A' hopen hlift hpatch hconn hball hnot hmeet
  have hC₀ := zero_lt_one.trans_le hC
  have hΛ₀ := hC₀.trans hΛ
  have hstart : (D₀ ∩ A).Nonempty := by
    obtain ⟨y, ⟨hy, x, hx, hp, hk, ht, hH⟩, hy'⟩ := hmeet
    exact ⟨y, hy', hy, x, hx, hp, hk, (by linarith only [ht, hρ]),
      hH.trans_le (div_le_self (sq_nonneg _) (hC.trans hΛ.le))⟩
  have hfront : ∃ y ∈ D₀, y ∈ frontier A := by
    by_contra hno
    refine hnot (hconn.subset_of_closure_inter_subset hopen hstart ?_)
    intro y hy
    by_contra hna
    exact hno ⟨y, hy.2, hy.1, fun hint => hna (interior_subset hint)⟩
  obtain ⟨y, hy, hf⟩ := hfront
  have hyD := hball y hy (mem_ball_self hr.1)
  obtain ⟨x, hx, rfl, hk, ht, hH, heq⟩ := hlift y ⟨frontier_subset_closure hf, hyD⟩
  obtain ⟨hfin, _, u, _, hu⟩ := hpatch x hx hyD ht hH
  refine ⟨P x, hy, hf, hball _ hy, disjoint_left.mpr ?_⟩
  rintro z hz ⟨_, b, hb, hpb, hkb, htb, hHb⟩
  obtain ⟨hs, hp, _, _, _, hku, hrad, _, hheight⟩ := hu z hz
  have hub : u z = b := tube_rank_unique he hi hs hb (hp.trans hpb.symm)
    ((hku.trans hk).trans hkb.symm) (hku.trans_lt hfin)
  rw [hub] at hrad hheight
  rcases heq hf with hlow | hhigh
  · linarith only [(abs_le.mp hrad).2, hlow, htb, mem_ball.mp hz, hr.2]
  · have hslope : C * h b < ρ ^ 2 := by
      refine (mul_lt_mul_of_pos_left hHb hC₀).trans_le ?_
      refine (mul_le_mul_of_nonneg_right hΛ.le (div_nonneg (sq_nonneg _) hΛ₀.le)).trans_eq ?_
      exact mul_div_cancel₀ _ hΛ₀.ne'
    exact hslope.not_ge (hhigh.symm.trans_le hheight)

end RemovableSingularityLean.OneSidedCurvature
