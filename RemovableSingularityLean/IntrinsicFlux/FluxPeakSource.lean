/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherGraphEquation
import RemovableSingularityLean.RemovalCriteria.WhiteJet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Keeping the chart scale in the source term

§5. The Lipschitz bound for the mixed trace on a
normalized tangent graph retains the factor t. This permits division
by the Hessian size as soon as the latter dominates t.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

theorem flux_peak_source {F : E3 → E3 → ℝ} {M t R : ℝ} (hM : 1 ≤ M)
    (hlip : ∀ z ∈ W, ∀ w ∈ W,
      |mixedNormalTrace F z.1 z.2 - mixedNormalTrace F w.1 w.2| ≤ M * dist z w)
    {q n : E3} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    (ht : 0 < t) (ht' : t < 1 / 4) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w)
    (hc : ∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y)
    (hd : ∀ y ∈ ball 0 R, ‖D u y‖ ≤ 1)
    (hH : ∀ y ∈ ball 0 R, ‖D (D u) y‖ ≤ 54)
    (hg : ∀ y ∈ ball 0 R, ‖i y + u y • n‖ ≤ 1)
    (hp : ∀ y ∈ ball 0 R, ‖q + t • (i y + u y • n)‖ ≤ 1 / 2) :
    let Z := fun y => (q + t • (i y + u y • n), n - i (gradient u y))
    let f := fun y => t * mixedNormalTrace F (Z y).1 (Z y).2
    ∀ y ∈ ball 0 R, ∀ z ∈ ball 0 R,
      |f y - f z| ≤ t * (M * (3+54) * dist y z) := by
  intro Z f
  obtain ⟨hb,hl⟩ := white_graph_jet (q := 0) (s := R) (v := u) (by norm_num)
    ht ht' hn hi (by
      intro y hy
      refine ⟨hc y hy,(hd y hy).trans (by norm_num),hg y hy,?_⟩
      intro b c hb hc
      have hh := ((D (D u) y b).le_of_opNorm_le ((D (D u) y).le_of_opNorm_le (hH y hy) b) c)
      rwa [Real.norm_eq_abs,hb,hc,mul_one,mul_one] at hh)
  have hmem (y) (hy : y ∈ ball (0:Plane) R) : Z y ∈ W := by
    refine ⟨mem_closedBall_zero_iff.mpr (hp y hy),mem_closedBall_zero_iff.mpr ?_,(hb y hy).2.1⟩
    refine (norm_sub_le _ _).trans ?_
    rw [hn,i.norm_map,← (toDual ℝ Plane).norm_map (gradient u y),toDual_gradient]
    linarith only [hd y hy]
  intro y hy z hz
  have hdist : dist (Z y) (Z z) ≤ (3+54) * dist y z := by
    have h := hl y hy z hz
    unfold Z
    simp only [Prod.dist_eq,zero_add,dist_add_left] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)
  unfold f
  rw [← mul_sub,abs_mul,abs_of_pos ht,mul_assoc M]
  exact mul_le_mul_of_nonneg_left ((hlip _ (hmem y hy) _ (hmem z hz)).trans
    (mul_le_mul_of_nonneg_left hdist (zero_le_one.trans hM))) ht.le

end RemovableSingularityLean.IntrinsicFlux
