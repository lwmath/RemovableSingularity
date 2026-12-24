/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCutCost
public import RemovableSingularityLean.Weights.BandMomentMargins
public import RemovableSingularityLean.Weights.BandMomentPartition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The annular tests on the physical band

§6 and §7. Both the count and the
annular comparison use this cutoff. The constant precedes the
choice of exponent, band and number of steps.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Filter Metric MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped ContDiff Topology RealInnerProductSpace

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_moment_cut_family :
    ∃ B : ℝ, 0 < B ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ →
    ∀ {M H : ℝ} {j : ℕ} {δ : ℕ → ℝ}, 0 < j → 400*j+8 ≤ M → 2 ≤ H →
    let V := countCore S M δ j
    let d := relativeCurvatureRadius S
    let E := {z ∈ V | M/4 ≤ |logRadius z - M|}
    let F := {z ∈ V | d z ≤ H*bandCutoff (δ j*M)}
    ∃ (N : ℕ) (χ : E3 → ℝ) (v : ℕ → E3 → ℝ),
      LocallyLipschitzOn S χ ∧ (∀ n, LocallyLipschitzOn S (v n)) ∧
      (∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ countInterior S M δ j, χ x = 1) ∧
      (∀ x ∈ S, x ∉ V → χ =ᶠ[𝓝[S] x] fun _ => 0) ∧
      (∀ n, ∀ x ∈ S, (x ∉ V ∨ ‖x‖ < growthRadius n / 2 ∨ 2 * growthRadius n < ‖x‖) →
        v n =ᶠ[𝓝[S] x] fun _ => 0) ∧
      (∀ x ∈ V, χ x^2 = ∑ n ∈ Finset.range N, v n x^2) ∧
      ∀ᵐ x ∂radialMeasure.restrict V,
        (∀ n, DifferentiableWithinAt ℝ (v n) S x) ∧
        (∑ n ∈ Finset.range N, ‖‖x‖ • gapBaseGradient S (v n) x‖^2) ≤
          B*χ x^2 + B*(E.indicator (fun _ => 1) x + F.indicator (fun y => d y^(-2:ℝ)) x) := by
  obtain ⟨p,C,hp,hC,hpart⟩ := band_moment_partition
  let B := max (2*C) 1024
  refine ⟨B,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro S hs hs' M H j δ hj hM hH V d E F
  have hM' : 0 ≤ M := by linarith only [hM,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨N,hN⟩ := hpart M hM'
  let L := bandCutoff (δ j*M)
  have hL : 0 < L := exp_pos _
  obtain ⟨a,b,ha,hb,hr,hd⟩ := band_moment_margins hM hL
  let χ := fun x => a (logRadius x) * b (d x)
  let q := fun n t => p (t-initialScale n) * a t
  let v := fun n x => p (logRadius x - initialScale n) * χ x
  have hp₁ : ContDiff ℝ 1 p := hp.of_le (by decide)
  have hq (n) : ContDiff ℝ 1 (q n) :=
    (hp₁.comp (contDiff_id.sub contDiff_const)).mul ha
  have hv (n) : v n = fun x => q n (logRadius x) * b (d x) := by
    funext x
    simp only [v,q,χ,mul_assoc]
  have hV := count_core_measurable hs hs' M δ j
  have hstop (x) (hx : x ∈ S) (hx' : x ∉ V) : χ =ᶠ[𝓝[S] x] fun _ => 0 := by
    have hc : ContinuousWithinAt logRadius S x :=
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr (hs'.1 hx).2)).neg).continuousWithinAt
    have hc' : ContinuousWithinAt d S x := initial_radius_continuous hs hs' x hx
    filter_upwards [hc.eventually (gt_mem_nhds (show logRadius x < logRadius x+1 by linarith)),
      hc.eventually (lt_mem_nhds (show logRadius x-1 < logRadius x by linarith)),
      hc'.eventually (gt_mem_nhds (show d x < d x+L/2 by linarith))] with y hy hy' hy''
    by_contra hn
    obtain ⟨h₁,h₂⟩ := (hr _).2.2.1 (left_ne_zero_of_mul (show χ y ≠ 0 from hn))
    have h₃ := (hd _).2.2.1 (right_ne_zero_of_mul (show χ y ≠ 0 from hn))
    apply hx'
    refine ⟨⟨hx,norm_pos_iff.mpr (hs'.1 hx).2,?_,?_⟩,Or.inr ?_⟩
    · linarith only [hy,h₁]
    · linarith only [hy',h₂]
    change L < d x
    change 3*L/2 < d y at h₃
    linarith only [h₃,hy'']
  refine ⟨N,χ,v,(band_moment_cut_product hs hs' ha hb).1,fun n => ?_,?_,?_,hstop,?_,?_,?_⟩
  · rw [hv]
    exact (band_moment_cut_product hs hs' (hq n) hb).1
  · intro x _
    have h₁ := (hr (logRadius x)).1
    have h₂ := (hd (d x)).1
    exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩
  · intro x hx
    have h := hx.2.resolve_left hj.ne'
    unfold χ
    rw [(hr _).2.2.2.1 (by linarith only [hx.1.2.2.1]) (by linarith only [hx.1.2.2.2]),
      (hd _).2.2.2.1 h.le,one_mul]
  · intro n x hx hz
    by_cases h : x ∈ V
    · have h' : ∀ᶠ y in 𝓝[S] x, ‖y‖ < growthRadius n / 2 ∨ 2 * growthRadius n < ‖y‖ := by
        rcases hz.resolve_left (not_not.mpr h) with hi|hi
        · exact ((continuous_norm.continuousAt (x := x)).continuousWithinAt.eventually (gt_mem_nhds hi)).mono fun _ hy => Or.inl hy
        exact ((continuous_norm.continuousAt (x := x)).continuousWithinAt.eventually (lt_mem_nhds hi)).mono fun _ hy => Or.inr hy
      filter_upwards [self_mem_nhdsWithin,h'] with y hy hy'
      unfold v
      by_cases hy₀ : y ∈ V
      · apply mul_eq_zero_of_left
        by_contra hn
        obtain ⟨hl,hu⟩ := ((hN y hy₀).2.2 n).2 (Or.inl hn)
        exact hy'.elim (not_lt.mpr hl.le) (not_lt.mpr hu.le)
      exact mul_eq_zero_of_right _ ((hstop y hy hy₀).self_of_nhdsWithin hy)
    filter_upwards [hstop x hx h] with y hy
    exact mul_eq_zero_of_right _ hy
  · intro x hx
    simp only [v,mul_pow,← Finset.sum_mul,(hN x hx).1,one_mul]
  have hrad : (radialMeasure.restrict V) ≪ (surfaceMeasure E3).restrict V := by
    rw [radialMeasure,restrict_withDensity hV]
    exact withDensity_absolutelyContinuous _ _
  have hsub : V ⊆ S := fun _ hx => hx.1.1
  have hae := ae_restrict_of_ae_restrict_of_subset hsub (initial_radius_ae hs hs').2
  filter_upwards [ae_restrict_mem hV,hrad.ae_le hae] with x hx hdx
  have hxS := hsub hx
  have hpos : 0 < d x := hL.trans (hx.2.resolve_left hj.ne')
  obtain ⟨ha₀,ha₁,_,_,ha₂⟩ := hr (logRadius x)
  obtain ⟨hb₀,hb₁,_,_,hb₂⟩ := hd (d x)
  have h := (band_moment_cut_cost (M := M) hs hs' ha hb hp₁ hL hH hxS hdx hpos
    ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ (hN x hx).1 (hN x hx).2.1).2
  refine ⟨fun n => ?_,h.trans ?_⟩
  · rw [hv]
    exact ((band_moment_cut_product hs hs' (hq n) hb).2 x hxS hdx).1
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) ?_
  have h' : 0 ≤ E.indicator (fun _ => (1:ℝ)) x + F.indicator (fun y => d y^(-2:ℝ)) x :=
    add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun y _ => rpow_nonneg
        (show 0 ≤ d y from div_nonneg ENNReal.toReal_nonneg (norm_nonneg y)) _) _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h')
  apply le_of_eq
  congr 1
  simp only [E,F,d,Set.indicator,mem_ofPred_eq,hx,hxS,true_and,L]

end RemovableSingularityLean.Weights
