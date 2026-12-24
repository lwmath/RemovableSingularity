/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallChain
import RemovableSingularityLean.OneSidedCurvature.TubeWallGlue
import RemovableSingularityLean.OneSidedCurvature.TubeWallHitScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Propagation to an interior boundary of the low domain

§4. Test any height strictly above
the target. If the boundary never reaches it, truncate at an
intermediate value and propagate from the omitted disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_hit_flux (hW : planarFluxWeakHarnack) {l₀ K R b δ : ℝ}
    (hl : 0 < l₀) (hK : 0 < K) (hR : 0 < R) (hb : 0 < b) (hδ : 0 < δ) (M : ℝ) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ {D D₀ A : Set Plane} {g : Plane → ℝ}
      {X : Plane → Plane →L[ℝ] ℝ} {ρ : ℝ} {x z : Plane},
      Convex ℝ D₀ → (∀ p ∈ D₀, closedBall p (5 * R) ⊆ D) → IsOpen A →
      (∀ y ∈ A, 0 < g y ∧
        ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 X y ∧
        ‖X y‖ ≤ K * (|g y| + ‖gradient g y‖) ∧
        l₀ * ‖gradient g y‖ ^ 2 ≤ X y (gradient g y) + K * |g y| * ‖gradient g y‖ ∧
        |wallDiv X y| ≤ K * (|g y| + ‖gradient g y‖)) →
      (∀ y ∈ frontier A ∩ D, ContinuousAt g y) →
      ρ ∈ Ioc (0 : ℝ) ε → z ∈ D₀ → x ∈ A ∩ D₀ → dist z x ≤ M →
      Disjoint (ball z (ρ * b)) A →
      ∀ a : ℝ, (ρ ^ 4) ^ (-δ) * g x < a → ∃ y ∈ frontier A ∩ D, g y < a := by
  obtain ⟨q,hq,hscale⟩ := tube_wall_hit_scale hδ
  obtain ⟨B,hB,hchain⟩ := tube_wall_chain hW hl
    (show 0 < K + 3 * K ^ 2 / (2 * l₀) by positivity) hR M hq
  obtain ⟨ε,hε,hs⟩ := hscale hb hB
  refine ⟨min ε (R / b),⟨lt_min hε.1 (by positivity),(min_le_left _ _).trans hε.2⟩,?_⟩
  intro D D₀ A g X ρ x z hc hball ho hg hcont hρ hz hx hdist hmiss a ha
  have hx' := (hg x hx.1).1
  obtain ⟨t,ht,hta⟩ := exists_between ha
  have hρ' := hρ.1
  have ht' : 0 < t := lt_trans (by positivity) ht
  by_contra! hno
  obtain ⟨v,Z,hv,hvg,hcst⟩ := tube_wall_glue hl hK ht' ho hg
    (D := D) (fun y hy => ⟨hcont y hy,hta.trans_le (hno y hy)⟩)
  have hrad : ρ * b ∈ Ioc (0 : ℝ) R :=
    ⟨mul_pos hρ.1 hb,(le_div_iff₀ hb).mp (hρ.2.trans (min_le_right _ _))⟩
  have hsub : ball z (ρ * b) ⊆ D := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [hrad.2]))).trans (hball z hz)
  have htest := hchain hc hball hv hz hx.2 hdist hrad (pow_pos (div_pos ht' (by norm_num :
    (0:ℝ) < 3)) q) (fun w hw => by rw [hcst w (hsub hw) (disjoint_left.mp hmiss hw)])
  have hlow := pow_le_pow_left₀ (hv x (hball x hx.2
    (mem_closedBall_self (by positivity)))).1.le (hvg x hx.1) q
  exact ht.not_ge (hs ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩ hx' ht'
    (htest.trans (mul_le_mul_of_nonneg_left hlow hB.le)))


end RemovableSingularityLean.OneSidedCurvature
