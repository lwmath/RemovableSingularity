/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.ChartBounds
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JORadial
public import RemovableSingularityLean.Weights.BandMomentPotential
import RemovableSingularityLean.Weights.BandSwitchTensor
import Mathlib.Tactic.Positivity

/-!
# One physical potential for all annuli and edge equations

§7. The frame formula, lower bound and curvature cost use
one continuous potential. Both constants are chosen before the weights.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Bundle Manifold LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_moment_potential_chart (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S : Set E3} (hs : embedded_surface S)
    (hp : proper_in S (ball (0:E3) 1 \ {(0:E3)})) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let ν := fun x => gapBaseNormal S x x
    ∃ (q : E3 → ℝ) (C J : ℝ), 0 ≤ C ∧ 0 < J ∧ ContinuousOn q S ∧
      (∀ x ∈ S, ∃ e : Fin 2 → E3, Orthonormal ℝ e ∧ (∀ i, ⟪ν x,e i⟫ = 0) ∧
        q x = joQ F (x,ν x) e (fun i => gapTangentialShape S (gapBaseNormal S x) x (e i))) ∧
      (∀ x ∈ S, -C ≤ q x ∧ q x ≤ C*(1+gapBaseCurvature S x^2)) ∧
      ∀ R : ℝ, ∀ {T : Set E3}, embedded_surface T → ∀ y ∈ T, R • y ∈ S →
        let P := joP (fun z => F ((0:E3) + R • z)) (y,gapBaseNormal T y y)
        (∀ v, 0 ≤ P v v ∧ P v v ≤ J*‖v‖^2) ∧ ∀ v w, P v w = P w v := by
  intro F ν
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨l,K,hl,hK,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  obtain ⟨J,hJ,hP⟩ := band_switch_tensor he hG htarget
  have hu (x) (hx : x ∈ S) := ball_subset_closedBall (hp.1 hx).1
  have hf (x) (hx : x ∈ S) (n) (hn : n ≠ 0) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,n) :=
    contDiffAt_chartIntegrand hc hi hG (htarget (hu x hx)) hn
  obtain ⟨q,hq,hframe⟩ := band_moment_potential (F := F) hs (chartIntegrand_smul φ hG) hf
  let C := max (K^2/l+3*K) (8*K)
  refine ⟨q,C,J,by unfold C; positivity,hJ,hq,hframe,?_,?_⟩
  · intro x hx
    have hn := norm_gapBaseNormal hs hx
    have hg := hf x hx _ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
    obtain ⟨_,⟨_,h₂,h₃⟩,hell⟩ := hb x (hu x hx) _ hn
    obtain ⟨h₁,h₂'⟩ := band_moment_potential_bound hs hx hl hg h₂ h₃ (fun w hw =>
      (hell w hw).trans_eq (chart_vertical_hessian (hg.of_le (by decide)) w w).symm)
      (hframe x hx)
    exact ⟨(neg_le_neg (le_max_left _ _)).trans h₁,
      h₂'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  intro R T ht y hy hy' P
  have hn := norm_gapBaseNormal ht hy
  have heq : P = joP F (R • y,gapBaseNormal T y y) := by
    change joP F ((0:E3) + R • y,gapBaseNormal T y y) = _
    rw [zero_add]
  rw [heq]
  exact ⟨hP _ (hu _ hy') _ hn,joP_symmetric (hf _ hy' _
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)))⟩

end RemovableSingularityLean.Weights
