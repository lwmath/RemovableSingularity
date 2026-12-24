/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallCompare
public import RemovableSingularityLean.OneSidedCurvature.TubeWallPatch
public import RemovableSingularityLean.OneSidedCurvature.TubeRankPatch
import RemovableSingularityLean.OneSidedCurvature.TubeWallLow
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A uniform patch at each low point

§4. Fix the relative radius and the
height comparison before the polynomial area bound or the height
multiplier. Apply the intervening slab estimate only after Harnack.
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
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem image_restrict {S : Set E3} {D A : Set Plane} {P : E3 → Plane}
    {u : Plane → E3} (hp : Continuous P) (ho : IsOpen A) (ha : A ⊆ D)
    (hg : ∀ y ∈ D, P (u y) = y ∧ u '' D ∈ 𝓝[S] (u y)) {y : Plane} (hy : y ∈ A) :
    u '' A ∈ 𝓝[S] (u y) := by
  have hpy : P (u y) ∈ A := (hg y (ha hy)).1.symm ▸ hy
  filter_upwards [(hg y (ha hy)).2, mem_nhdsWithin_of_mem_nhds
    (hp.continuousAt.preimage_mem_nhds (ho.mem_nhds hpy))] with z hz hpz
  obtain ⟨v,hv,rfl⟩ := hz
  exact ⟨v,(hg v hv).1 ▸ (show P (u v) ∈ A from hpz),rfl⟩

theorem tube_wall_rank (hN : planarFluxHarnack) {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ R ∈ Ioc (0 : ℝ) (1 / 4), ∃ M : ℝ, 1 ≤ M ∧ ∀ {C H : ℝ}, 0 < C → 0 < H →
    ∀ β : ℝ, ∃ δ ∈ Ioc (0 : ℝ) 1,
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
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {ρ d : ℝ} {S U : Set E3} {e x : E3} {w : E3 → ℝ} {K : Set E3},
      let h := graphHeight e w
      let P := i.toContinuousLinearMap.adjoint
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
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
      ρ ∈ Ioc (0 : ℝ) δ → IsCompact K → cthickening (ρ * R) K ⊆ U ∩ ball 0 (1 / 4) →
      (∀ y ∈ S, P y ∈ ball (P x) (ρ * R + ρ * R) → h y ≤ M * H * ρ ^ 2 → y ∈ K) →
      μ S ≤ E (C * ρ ^ (-β)) →

      x ∈ S → closedBall x ρ ⊆ U → 0 < d → ρ ≤ cappedRadius S d x → h x ≤ H * ρ ^ 2 →
      tubeWallPatch S e P h d (ρ * R) M x := by
  obtain ⟨a,ha,hlow⟩ := tube_wall_low hL.le
  obtain ⟨M,hM,hcompare⟩ := tube_wall_compare hN hl hL
  let R := a / 32
  have hR : 0 < R := div_pos ha.1 (by norm_num)
  have hR' : R ≤ 1 / 4 := by unfold R; linarith [ha.2]
  refine ⟨R,⟨hR,hR'⟩,M,hM,?_⟩
  intro C H hC hH β
  obtain ⟨δ,hδ,hlow'⟩ := hlow hH
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨ε,hε,hrank⟩ := tube_rank_patch hΛ hl hL.le hJ₀ hR hR
    (by linarith) hC (mul_pos hM' hH) β
  refine ⟨min δ ε,⟨lt_min hδ.1 hε.1,(min_le_left _ _).trans hδ.2⟩,?_⟩
  intro F hb hh hf hell hu₃ hjoint
    i ρ d S U e x w K h P hi ho hu he hw hd hm href hs hp₀ hmiss hstat₀ hstable₀
    hor hfoot hρ hk hth hcover hμ hx hball hd₀ hr hhx
  have hpos (z) (hz : z ∈ S) : 0 < h z := (hp₀.1 hz).2
  have hcont : ContinuousOn h U := fun z hz =>
    (graphHeight_jet_bounds he (hw z hz) (hd z hz) (hm z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨hp,hstat,_⟩ := weight_lower_face ho hcont hp₀ hmiss hstat₀ hstable₀
  have hρ' : ρ ∈ Ioc (0 : ℝ) δ := ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  obtain ⟨u,hx',hc,hg⟩ := hlow' he hi hw hd hm hs hp hx hball hρ' hd₀ hr
    (fun z hz _ => (hpos z hz).le) hhx
  let r := ρ * (R + 3 * R)
  have hr' : r ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨mul_pos hρ.1 (by positivity),?_⟩
    exact (mul_le_of_le_one_right hρ.1.le (by linarith : R + 3 * R ≤ 1)).trans
      (hρ'.2.trans hδ.2)
  have h₄ : closedBall (P x) (4 * r) ⊆ ball (P x) (a * ρ) := by
    apply closedBall_subset_ball
    unfold r R
    linarith only [mul_pos ha.1 hρ.1]
  have hu' := hu.trans (closedBall_subset_ball (by norm_num : (1:ℝ) / 2 < 1))
  have hcomp := hcompare (fun y hy n hn => (hb y hy n hn).1) hh hf hu₃ hell he hi ho hu'
    hs hp.1 hstat href hw hd hfoot isOpen_ball hg hpos hr' h₄
  rw [hx'] at hcomp
  have h₁ : ball (P x) r ⊆ ball (P x) (a * ρ) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr'.1]))).trans h₄
  have h₂ : ball (P x) (ρ * R) ⊆ ball (P x) r := ball_subset_ball
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hρ.1.le)
  have hg' (y) (hy : y ∈ ball (P x) (a * ρ)) := (hg y hy).2
  have hg'' (y) (hy : y ∈ ball (P x) (a * ρ)) := And.intro (hg' y hy).1 (hg' y hy).2.1
  obtain ⟨k,hk'⟩ := hrank hb hh hf hell hjoint hi ho hu he hw hd hm href hs hp₀ hmiss hstat₀ hstable₀ hor hfoot
    ⟨hρ.1,hρ.2.trans (min_le_right _ _)⟩ hk hth hcover hμ (hc.mono h₁)
    (fun y hy => ⟨(hg y (h₁ hy)).1,(hg' y (h₁ hy)).1,
      image_restrict P.continuous isOpen_ball h₁ hg'' hy⟩)
    (fun y hy => (hcomp y hy).1.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hhx hM'.le))
  have hp₀' : P x ∈ ball (P x) (ρ * R) := mem_ball_self (mul_pos hρ.1 hR)
  have hcenter := hk' _ hp₀'
  rw [hx'] at hcenter
  refine ⟨by rw [hcenter.1]; simp, ?_,u,hx',?_⟩
  · rw [hcenter.1]
    exact hcenter.2
  intro y hy
  have hy' := h₁ (h₂ hy)
  refine ⟨(hg y hy').1,(hg' y hy').1,
    image_restrict P.continuous isOpen_ball (h₂.trans h₁) hg'' hy,
    (hg' y hy').2.2.1,(hg' y hy').2.2.2,(hk' y hy).1.trans hcenter.1.symm,?_,hcomp y (h₂ hy)⟩
  have hd' := tube_wall_distance (u := u) d (fun {_} hz => (hg _ hz).1)
    (fun z hz => (hg' z hz).2.2) hy' (h₁ (h₂ hp₀'))
  rwa [hx'] at hd'

end RemovableSingularityLean.OneSidedCurvature
