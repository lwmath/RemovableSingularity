/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTiltList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The relative error on the actual normal through an atom

§6. The tilt, normal segment, and all gradients are
controlled by a common small number chosen before the labels.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => fderiv ℝ


theorem band_tilt_actual (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C K : ℝ, 0 < C ∧ 1 ≤ K ∧
    ∀ {S Ω : Set E3}, embedded_surface S → proper_in S Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) S Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) S Ω →
    ∀ {c e : E3} {j : Plane →ₗᵢ[ℝ] E3} {a L : ℝ} {u : ℝ → Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    bandCommonList S c e a L j u →
    ∀ {ρ : ℝ}, 0 < ρ → L * ‖c‖ / a ≤ ρ →
    let ε := K * ρ
    ε ^ 2 ≤ ρ → C * ε^2 ≤ 1/8 →
    ∀ y ∈ ball (0:Plane) (1/4), ‖y‖ ≤ ρ →
    ∀ r ∈ bandAtoms S c e L,
    let x := c + a • (j y + u r y • e)
    let A := bandAtoms S c e L
    ∃ (w : Plane) (b : ℝ) (τ : ℝ → ℝ),
      let n := j w + b • e
      ‖w‖ ≤ ε ∧ 3/4 ≤ b ∧ ‖w‖ ^ 2 + b ^ 2 = 1 ∧
      (n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x) ∧ τ r = 0 ∧
      (∀ t ∈ A, |τ t| ≤ ε ∧ x + (a*τ t) • n ∈ S ∧
        y + τ t • w ∈ ball 0 1 ∧ u r y + τ t*b = u t (y + τ t • w) ∧
        ∀ s : ℝ, y + s • w ∈ ball 0 1 → u r y + s*b = u t (y + s • w) → s = τ t) ∧
      StrictMonoOn τ A ∧
      ∀ s ∈ A, ∀ t ∈ A, s < t →
        |(τ t - τ s) - (u t y - u s y)| ≤ 4*(C*ε^2)*(u t y-u s y) := by
  obtain ⟨C,hC,hpair⟩ := band_tilt_pair he hs hG hk hsub
  obtain ⟨B',hB,hgap⟩ := band_common_gap he hs hG hk hsub
  let K := 120 + 4*B'
  have hK : 1 ≤ K := by unfold K;linarith
  refine ⟨C,K,hC,hK,?_⟩
  intro S Ω hS hp hstat hstable c e j a L u ha ha' hball h ρ hρ hL ε hε hsmall y hy hy' r hr x A
  have H := hgap hS hp hstat hstable ha ha' hball h
  obtain ⟨w,b,hw,hb,hunit,hn⟩ := band_list_normal hS ha h hy hr
  have hw' : ‖w‖ ≤ 1 := by nlinarith only [hunit,sq_nonneg b]
  obtain ⟨τ,h0,hτ⟩ := band_list_hits h hy hw' hb hr
  have htan : ‖w‖ ≤ ε := by
    refine hw.trans (((H y (ball_subset_ball (by norm_num) hy)).2 r hr).trans ?_)
    unfold ε K
    linarith only [hy',hρ,mul_le_mul_of_nonneg_left hL hB.le,mul_pos hB hρ]
  have hlen (t) (ht : t ∈ A) : |τ t| ≤ ε := by
    have H' := band_list_separation h hy ha hB.le (fun z hz => (H z hz).1) hr ht
    have hdiff : |t-r| ≤ 2*L := (abs_sub _ _).trans (by linarith only [ht.1,hr.1])
    have hd : |t-r| * ‖c‖ / a ≤ 2 * ρ := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)) ha.le).trans ?_
      rw [mul_assoc,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hL (by norm_num)
    have H'' := H'.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    unfold ε K
    linarith only [H'',(hτ t ht).1,hρ]
  obtain ⟨he',hj,_,_,_,_,hu,ho⟩ := h
  have hstep (s) (hs : s ∈ A) (t) (ht : t ∈ A) (hst : s < t) :
      τ s < τ t ∧ |(τ t - τ s) - (u t y - u s y)| ≤ 4*(C*ε^2)*(u t y-u s y) := by
    obtain ⟨hs₁,_,hs₂,hs₃⟩ := hu s hs
    obtain ⟨ht₁,_,ht₂,ht₃⟩ := hu t ht
    refine hpair hS hp hstat hstable ha ha' hball he' hj hs₁ ht₁ hs₂ ht₂ hs₃ ht₃
      (fun z hz => ho z hz hs ht hst) hy htan (by linarith) hunit (hlen _ hs) (hlen _ ht)
      ?_ (hτ s hs).2.2.1 (hτ t ht).2.2.1 hsmall
    intro z hz
    have H₀ : ‖z‖ ≤ 2 * ρ := by
      rw [mem_closedBall,dist_eq_norm] at hz
      linarith only [norm_le_norm_sub_add z y,hz,hε,hy']
    have hr' : ρ ≤ 1/8 := by
      have hk : 8 ≤ K := by unfold K;linarith
      have h₁ := mul_le_mul_of_nonneg_right hk hρ.le
      have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
      unfold ε at hε
      nlinarith only [h₂,hε,hρ]
    have hz' : z ∈ ball (0:Plane) (1/2) := mem_ball_zero_iff.mpr (by linarith only [H₀,hr'])
    refine ((H z hz').2 t ht).trans ?_
    unfold ε K
    linarith only [H₀,hρ,mul_le_mul_of_nonneg_left hL hB.le,mul_pos hB hρ]
  exact ⟨w,b,τ,htan,hb,hunit,hn,h0,fun t ht => ⟨hlen t ht,(hτ t ht).2.2.2.1,
    (hτ t ht).2.1,(hτ t ht).2.2.1,(hτ t ht).2.2.2.2⟩,
    fun _ hs _ ht hst => (hstep _ hs _ ht hst).1,
    fun s hs t ht hst => (hstep s hs t ht hst).2⟩

end RemovableSingularityLean.Weights
