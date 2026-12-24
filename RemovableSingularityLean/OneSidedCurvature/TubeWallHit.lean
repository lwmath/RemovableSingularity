/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallStrict
public import RemovableSingularityLean.OneSidedCurvature.TubeWallRank
public import RemovableSingularityLean.OneSidedCurvature.TubeWallHitGraph
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary hit on the original ranked surface

§4. Use common bounds on
the integrand and a compact interior cover of the low region. The
patch size and height comparison precede both margins and the
polynomial area cost. The strict test form of w:hit gives actual
boundary points without requiring an attained infimum.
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

theorem tube_wall_hit (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    {L l Λ : ℝ}
    (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 < L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ b ∈ Ioc (0 : ℝ) (1 / 4), ∃ M : ℝ, 1 ≤ M ∧
    ∀ {C R δ : ℝ}, 0 < C → 0 < R → 0 < δ → ∀ β N : ℝ, ∃ ε ∈ Ioc (0 : ℝ) 1,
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
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {ρ d : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ}
      {K : Set E3} {D D₀ : Set Plane},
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
      ρ ∈ Ioc (0 : ℝ) ε → 0 < d → IsCompact K → cthickening ρ K ⊆ U ∩ ball 0 (1 / 4) →
      (∀ y ∈ S, P y ∈ cthickening ρ D → h y ≤ M * ρ ^ 2 → y ∈ K) →
      μ S ≤ E (C * ρ ^ (-β)) → IsOpen D → Convex ℝ D₀ →
      (∀ p ∈ D₀, closedBall p (5 * R) ⊆ D) → (∀ p ∈ D₀, ∀ q ∈ D₀, dist p q ≤ N) →
      (∀ y ∈ S, P y ∈ D → ρ ≤ cappedRadius S d y → h y ≤ ρ ^ 2 →
        tubeWallPatch S e P h d (ρ * b) M y) ∧
      ∀ (k : ℕ) (J : ℝ) (x : Plane),
        let A := tubeWallDomain S e P h d (2 * ρ) (ρ ^ 2) D k
        let A' := tubeWallDomain S e P h d (4 * ρ) (ρ ^ 2 / J) D k
        let u := tubeWallLift S e P k
        M < J → ¬ D₀ ⊆ A → x ∈ A' ∩ D₀ →
        ∀ a : ℝ, (ρ ^ 4) ^ (-δ) * h (u x) < a →
        ∃ y ∈ frontier A' ∩ D, h (u y) < a ∧ u y ∈ S ∧ P (u y) = y ∧
          tubeRank S e P (u y) = (k : ENat) + 1 ∧ 4 * ρ ≤ cappedRadius S d (u y) ∧
          h (u y) ≤ ρ ^ 2 / J ∧ (cappedRadius S d (u y) = 4 * ρ ∨ h (u y) = ρ ^ 2 / J) := by
  obtain ⟨b,hb',M,hM,hrank⟩ := tube_wall_rank hN hΛ hl hL hJ₀
  refine ⟨b,hb',M,hM,?_⟩
  intro C R δ hC hR hδ β N
  obtain ⟨ε,hε,hrank'⟩ := hrank hC zero_lt_one β
  obtain ⟨η,hη,hhit⟩ := tube_wall_hit_graph hW hl hL hR hb'.1 hδ N
  refine ⟨min ε (min η R),⟨lt_min hε.1 (lt_min hη.1 hR),(min_le_left _ _).trans hε.2⟩,?_⟩
  intro F hb hh hf hell hu₃ hjoint
    i ρ d S U e w K D D₀ h P hi ho hu he hw hd hm href hs hp₀ hmiss hstat₀ hstable₀
    hor hfoot hρ hcap hk hth hcover hμ hD hc hball hdiam
  have hh' (z) (hz : z ∈ U) : ContDiffAt ℝ 2 h z :=
    (graphHeight_jet_bounds he (hw z hz) (hd z hz) (hm z hz)).1
  have hcont : ContinuousOn h U := fun z hz => (hh' z hz).continuousAt.continuousWithinAt
  obtain ⟨hp,hstat,_⟩ := weight_lower_face ho hcont hp₀ hmiss hstat₀ hstable₀
  have hks : K ⊆ U := fun _ hz => (hth (self_subset_cthickening _ hz)).1
  have hk' := hp.isCompact_inter hk hks
  have hlow (y) (hy : y ∈ S) (hyD : P y ∈ D) (hyh : h y ≤ ρ ^ 2) : y ∈ K :=
    hcover y hy (self_subset_cthickening _ hyD)
      (hyh.trans (le_mul_of_one_le_left (sq_nonneg _) hM))
  have hr : ρ * b ∈ Ioc (0 : ℝ) ρ := ⟨mul_pos hρ.1 hb'.1,
    mul_le_of_le_one_right hρ.1.le (by linarith [hb'.2])⟩
  have hsum : ρ * b + ρ * b ≤ ρ := by
    linarith only [mul_le_mul_of_nonneg_left hb'.2 hρ.1.le,hρ.1]
  have hpatch (y) (hy : y ∈ S) (hyD : P y ∈ D) (hyr : ρ ≤ cappedRadius S d y)
      (hyh : h y ≤ ρ ^ 2) : tubeWallPatch S e P h d (ρ * b) M y := by
    have hu' : closedBall y ρ ⊆ U := fun _ hz =>
      (hth (closedBall_subset_cthickening (hlow y hy hyD hyh) ρ hz)).1
    refine hrank' hb hh hf hell hu₃ hjoint hi ho hu he hw hd hm href hs hp₀ hmiss hstat₀ hstable₀ hor hfoot
      ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩ hk ((cthickening_mono hr.2 K).trans hth)
      ?_ hμ hy hu' hcap hyr (by simpa only [one_mul] using hyh)
    intro z hz hzp hzh
    exact hcover z hz (closedBall_subset_cthickening hyD ρ
      (mem_closedBall.mpr ((mem_ball.mp hzp).le.trans hsum))) (by simpa only [mul_one] using hzh)
  refine ⟨hpatch,?_⟩
  intro k J x A A' u hJ hnot hx a ha
  obtain ⟨hρη,hρR⟩ := le_min_iff.mp (hρ.2.trans (min_le_right _ _))
  have hball' (p) (hp : p ∈ D₀) : ball p (ρ * b) ⊆ D :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      linarith only [hr.2,hρR,hR]))).trans (hball p hp)
  obtain ⟨hA,⟨z,hz,hdis⟩,hg,hbd⟩ := tube_wall_strict he hi hs (fun y hy => hh' y (hp.1 hy))
    hD hc hball' hk' inter_subset_left hρ.1 hr hM hJ
    (fun y hy hyD hyh => ⟨hy,hlow y hy hyD hyh⟩) hpatch hnot hx
  have hu' := hu.trans (closedBall_subset_ball (by norm_num : (1:ℝ) / 2 < 1))
  obtain ⟨y,hy,hyh⟩ := hhit (fun y hy n hn => (hb y hy n hn).1) hh hf hu₃ hell he hi
    ho hu' hs hp.1 hstat href hw hd hfoot hA hg (fun _ hz => (hp₀.1 hz).2)
    hc hball (fun y hy => (hbd y hy).1) ⟨hρ.1,hρη⟩ hz hx (hdiam z hz x hx.2) hdis a ha
  exact ⟨y,hy,hyh,(hbd y hy).2⟩


end RemovableSingularityLean.OneSidedCurvature
