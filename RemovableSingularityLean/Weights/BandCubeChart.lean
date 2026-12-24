/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeMetric
public import RemovableSingularityLean.Weights.BandCubeOutput
public import RemovableSingularityLean.Weights.BandChartEdge
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Freezing both pairings in the chart of the integrand

§6. A single bound for the changes of metric
and their duals works before choosing the line bandwidth. The accuracy
and the radius of the comparison can be fixed later. The second pairing
uses the rotated covector directly.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Manifold Real LocalGeometry OneSidedCurvature OrderedLine MeasureTheory
open InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "D" => closedBall (0:E3) 1

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_cube_chart (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : D ⊆ φ.target) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ K : ℝ, 1 ≤ K ∧
    (∀ x ∈ D, ∀ n : E3, ‖n‖ = 1 →
      (∀ v, ⟪n,v⟫ = 0 → joP F (x,n) v v ∈ Icc 0 (K*‖v‖^2)) ∧
      ‖tubeMetric F x n‖ ≤ K ∧ ‖-tubeCrossL n‖ ≤ K) ∧
    ∀ {A ε : ℝ}, 0 < A → 0 < ε →
    ∃ δ η : ℝ, 0 < δ ∧ η ∈ Ioc (0:ℝ) ε ∧
    ∀ o ∈ D, ∀ e : E3, ‖e‖ = 1 →
    ∃ (B : E3 →L[ℝ] E3) (R : (E3 →L[ℝ] E3) → E3 →L[ℝ] E3), ‖B‖ ≤ K ∧
    ∀ x ∈ D, ‖x-o‖ < δ → ∀ n : E3, ‖n‖ = 1 → (‖n-e‖ < δ ∨ ‖-n-e‖ < δ) →
    ∀ Q : E3 →L[ℝ] E3, Q = tubeMetric F x n ∨ Q = -tubeCrossL n →
    ‖R Q‖ ≤ K ∧
    ∀ {s : Finset ℝ} {m g : ℝ → ℝ} {θ T L J d c : ℝ},
      (∀ i ∈ s, 0 < m i) → 0 ∈ s → 0 < θ → 0 < T →
      Continuous g → Function.support g ⊆ Icc (L-J) (L+J) →
      (∀ t, 0 ≤ g t) → (∫ t, g t = 1) → 0 < d → c ∈ Icc (0:ℝ) 1 →
      ∀ (Z Y : ℝ → E3) (V : E3) (b : ℝ),
      (∀ i ∈ s, d*‖Z i‖ ≤ A) → ⟪n,Z 0⟫ = 0 →
      d/A * ‖V - interiorAverage s m g θ T (B ∘ Z) 0‖ ≤ η →
      (d/A * (d/A))*|b - edgeAverage s m g θ T (fun _ _ i => R Q (Y i)) (B ∘ Z) 0| ≤ η →
      let P := joP F (x,n)
      let H := svProj n (interiorAverage s m g θ T Z 0)
      let z := Z 0 - c • H
      let f := edgeAverage s m g θ T (fun _ _ i => Q (Y i)) Z 0
      ‖B (Z 0)‖^2 - P (Z 0) (Z 0) ≤ ε*(1/d^2) ∧
      P z z - ‖B (Z 0) - c • V‖^2 ≤ ε*(1/d^2) ∧
      |f| - |b| ≤ ε*(1/d^2) := by
  intro F
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨l₀,L₀,hl₀,hL₀,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  let l := min l₀ 1
  let L := max L₀ 1
  let K := L + (√l)⁻¹ * L
  have hl : 0 < l := lt_min hl₀ one_pos
  have hL : 1 ≤ L := le_max_right _ _
  have hL' := zero_lt_one.trans_le hL
  have hK : L ≤ K := le_add_of_nonneg_right (by positivity)
  have hg (x) (hx : x ∈ D) (n : E3) (hn : ‖n‖ = 1) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,n) :=
    contDiffAt_chartIntegrand hc hi hG (htarget hx) (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hh (x) (_ : x ∈ D) : ∀ w (t : ℝ), F x (t • w) = |t| * F x w :=
    chartIntegrand_smul φ hG x
  have hu (x) (hx : x ∈ D) (n : E3) (hn : ‖n‖ = 1) :=
    joP_bound (hg x hx n hn) ((hb x hx n hn).2.1.2.1.trans (le_max_left L₀ 1))
  have hp (x) (hx : x ∈ D) (n : E3) (hn : ‖n‖ = 1) (v) (hv : ⟪n,v⟫ = 0) :
      l*‖v‖^2 ≤ joP F (x,n) v v ∧ joP F (x,n) v v ≤ L*‖v‖^2 := by
    constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (((hb x hx n hn).2.2 v hv).trans_eq ?_)
      exact (chart_vertical_hessian ((hg x hx n hn).of_le (by decide)) v v).symm
    rw [sq,← mul_assoc]
    exact (le_abs_self _).trans (hu x hx n hn v v)
  have hq (x) (hx : x ∈ D) (n : E3) (hn : ‖n‖ = 1) :
      ‖tubeMetric F x n‖ ≤ L ∧ ‖-tubeCrossL n‖ ≤ L := by
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ hL'.le fun v => ?_
      rw [← (toDual ℝ E3).norm_map (tubeMetric F x n v)]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [Real.norm_eq_abs]
      change |⟪tubeMetric F x n v,w⟫| ≤ _
      rw [tube_metric_inner]
      exact hu x hx n hn v w
    rw [norm_neg]
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_) hL
    rw [one_mul,tubeCrossL_apply]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [tubeCross_norm_sq,hn,one_pow,one_mul]
    exact sub_le_self _ (sq_nonneg _)
  refine ⟨K,hL.trans hK,?_,?_⟩
  · intro x hx n hn
    obtain ⟨h₁,h₂⟩ := hq x hx n hn
    refine ⟨fun v hv => ?_,h₁.trans hK,h₂.trans hK⟩
    obtain ⟨ha,hb'⟩ := hp x hx n hn v hv
    exact ⟨le_trans (by positivity) ha,hb'.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _))⟩
  intro A ε hA hε
  let C := (3*(2*A)^2+2*L*(2*A))*A
  have hC : 0 < C := by unfold C; positivity
  let η := ε/(1+A^3+C+A^2)
  have hη : 0 < η := by unfold η; positivity
  have ht : (1+A^3+C+A^2)*η = ε := mul_div_cancel₀ _ (by positivity)
  have hsmall : η ≤ ε ∧ A^3*η ≤ ε ∧ C*η ≤ ε ∧ A^2*η ≤ ε := by
    constructor
    · linarith only [ht,mul_pos (pow_pos hA 3) hη,mul_pos hC hη,mul_pos (pow_pos hA 2) hη]
    refine ⟨?_,?_,?_⟩ <;>
      linarith only [ht,hη,mul_pos (pow_pos hA 3) hη,mul_pos hC hη,mul_pos (pow_pos hA 2) hη]
  obtain ⟨δ,hδ,hm⟩ := band_cube_metric_close (isCompact_closedBall _ _) (mul_pos hA hη)
    hl (min_le_right _ _) hL hg hh hp
  refine ⟨δ,η,hδ,⟨hη,hsmall.1⟩,?_⟩
  intro o ho e he'
  obtain ⟨B,hB,hcmp⟩ := hm o ho e he'
  have hB' : ‖B‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound _ hL'.le fun v => ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (hB v).2.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide)) (sq_nonneg _))
  obtain ⟨R,hR,hop⟩ := band_cube_output hl (fun v => (hB v).1) hB'
  refine ⟨B,R,hB'.trans hK,?_⟩
  intro x hx hxo n hn hne Q hQ
  constructor
  · have hq' := hq x hx n hn
    have hu' : ‖Q‖ ≤ L := hQ.elim (fun h => h ▸ hq'.1) (fun h => h ▸ hq'.2)
    exact (hR Q).trans ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans
      (le_add_of_nonneg_left hL'.le))
  intro s m g θ T L' J d c hpos h0 hθ hT hg' hs hnn hone hd hc' Z Y V b hz ht' hv he''
  obtain ⟨ha,hb',hc''⟩ := hop hn (hg x hx n hn) (hh x hx) hpos h0 hθ hT hg' hs hnn hone
    hd hA hη.le hc' (hcmp x hx hxo n hn hne) Z Y Q V b hz ht' hv he''
  have hnon : 0 ≤ 1/d^2 := by positivity
  rw [← mul_assoc _ A η] at hb'
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right hsmall.2.1 hnon),
    hb'.trans (mul_le_mul_of_nonneg_right hsmall.2.2.1 hnon),
    hc''.trans (mul_le_mul_of_nonneg_right hsmall.2.2.2 hnon)⟩

end RemovableSingularityLean.Weights
