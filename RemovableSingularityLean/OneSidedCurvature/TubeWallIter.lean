/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallIterCost
public import RemovableSingularityLean.OneSidedCurvature.TubeWeighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted mass after removing the complete graphs

§4, w:iter. The exponent is fixed
before the cap and margins. Choose the cost and threshold
before the window using its prescribed width. Use w:wd on the original surface,
with the same shift and power as in the surviving mass.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "B" => ball (0 : E3) 1

theorem tube_wall_iter (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {p : ℝ} (hp : 0 < p) :
    ∃ γ M : ℝ, 0 < γ ∧ 1 ≤ M ∧ ∀ {d R r : ℝ},
      0 < d → 0 < R → 0 < r → ∀ β N : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ ε ∈ Ioc (0 : ℝ) 1,
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 →
        ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L) →
      tubeChordBounds F J₀ →
    ∀ {K U : Set E3}, IsCompact K → IsOpen U → cthickening r K ⊆ U ∩ ball 0 (1 / 4) →
      U ⊆ closedBall 0 (1 / 2) →
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {ρ τ V Z : ℝ} {S : Set E3} {e : E3} {w : E3 → ℝ}
      {D D₀ : Set Plane},
      let h := graphHeight e w
      let P := i.toContinuousLinearMap.adjoint
      let T := tubeWallRemainder S P h D₀ Z
      let f := fun x => E ((h x + τ) ^ (-p))
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S →
      proper_in S (U ∩ {y | 0 < h y}) → (∀ x ∈ closure S ∩ U, h x ≠ 0) →
      stationary F S (U ∩ {y | 0 < h y}) → stable F S (U ∩ {y | 0 < h y}) →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ρ ∈ Ioc (0 : ℝ) ε → 0 < τ → (∀ x ∈ S, h x + τ ≤ 1) → ρ ^ 2 ≤ Z →
      (∀ y ∈ S, P y ∈ cthickening ρ D → h y ≤ M * ρ ^ 2 → y ∈ K) →
      μ S ≤ E V → V ≤ ρ ^ (-β) → IsOpen D → IsOpen D₀ → Convex ℝ D₀ →
      (∀ p ∈ D₀, closedBall p (5 * R) ⊆ D) → (∀ p ∈ D₀, ∀ q ∈ D₀, dist p q ≤ N) →
      (∫⁻ x in T, f x ∂μ) ≤ E (C * (ρ ^ 4) ^ γ) * (∫⁻ x in S, f x ∂μ) +
        E ((ρ ^ 4) ^ (-p)) * E V := by
  obtain ⟨η₀,hη₀,hwgt⟩ := tube_weighted_width_uniform hΛ hl hL.le hJ₀ hp
  obtain ⟨b,hb',M,hM,hhit⟩ := tube_wall_hit hN hW hΛ hl hL hJ₀
  obtain ⟨η,hη,hη'⟩ := exists_between hη₀.1
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show (0:ℝ) < min (1 / 4) (η / 8 / p) by positivity)
  have hsmall := (lt_div_iff₀' hp).mp (lt_min_iff.mp hδ').2
  refine ⟨η / 8,M,by positivity,hM,?_⟩
  intro d R r hcap hR hr β N
  obtain ⟨_,A,a,_,hA,ha,htail⟩ := hwgt η ⟨hη,hη'⟩ hcap hr
  obtain ⟨C,hC,ε,hε,hcost⟩ := tube_wall_iter_cost hb' hM hA hp
    ⟨hη,hη'.le.trans hη₀.2⟩ ⟨hδ,(lt_min_iff.mp hδ').1⟩ hsmall
  obtain ⟨α,hα,hpair⟩ := hhit zero_lt_one hR hδ β N
  refine ⟨C,hC,min ε (min α (min r (a / 6))),
    ⟨lt_min hε.1 (lt_min hα.1 (lt_min hr (by positivity))),(min_le_left _ _).trans hε.2⟩,?_⟩
  intro F hb hh hf hell hu₃ hjoint
    K U hk ho hth hu i ρ τ V Z S e w D D₀ h P T f hi he hw hd hm href hs hp₀ hmiss hstat hstable hor hfoot
    hρ hτ hH hZ hcover hV hv hD hD₀ hc hball hdiam
  obtain ⟨hρε,hρα,hρr,hρa⟩ := (show ρ ≤ ε ∧ ρ ≤ α ∧ ρ ≤ r ∧ ρ ≤ a / 6 by
    simpa only [le_min_iff] using hρ.2)
  have hμ : μ S ≤ E (1 * ρ ^ (-β)) := by
    rw [one_mul]
    exact hV.trans (ENNReal.ofReal_le_ofReal hv)
  have hpair' := hpair hb hh hf hell hu₃ hjoint hi ho hu he hw hd hm href hs hp₀ hmiss hstat hstable hor hfoot
    ⟨hρ.1,hρα⟩ hcap hk ((cthickening_mono hρr K).trans hth) hcover hμ hD hc hball hdiam
  have hsub : S ⊆ U := fun _ hx => (hp₀.1 hx).1
  have hproj (x) (hx : x ∈ S) : P x ∈ ball 0 1 := by
    have hle := (white_projection_lipschitz i).dist_le_mul x 0
    change dist (P x) (P 0) ≤ _ at hle
    rw [map_zero,NNReal.coe_one,one_mul] at hle
    exact mem_ball.mpr (hle.trans_lt ((mem_closedBall.mp (hu (hsub hx))).trans_lt (by norm_num)))
  have hsub' : D₀ ⊆ D := fun y hy => hball y hy (mem_closedBall_self (by positivity))
  refine hcost he hi ⟨hρ.1,hρε⟩ hτ hZ hV (fun _ hx => (hp₀.1 hx).2) hproj
    hD₀ hsub' hcover hpair' ?_
  have hw' := (htail hb hh hf hell hjoint hk ho hth hu hτ hH he hw hd hm href hfoot hs hp₀ hmiss hstat hstable hor).2 (6 * ρ)
    ⟨mul_pos (by norm_num) hρ.1,by linarith only [hρa]⟩
  rw [inter_eq_self_of_subset_left hsub] at hw'
  exact hw'


end RemovableSingularityLean.OneSidedCurvature
