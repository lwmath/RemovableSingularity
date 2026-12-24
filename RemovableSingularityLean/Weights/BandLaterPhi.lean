/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLaterCrossing
public import RemovableSingularityLean.Weights.BandCrossings
import Mathlib.Tactic.Linarith

/-!
# Oscillation of the later logarithmic averages

§6. Use a chart centered at the first point and align the
second normal to it. Recenter and interchange the points for the
other inequality. The matching can move the zero label.
-/

public section

namespace RemovableSingularityLean.Weights

open Finset Real OrderedLine MeasureTheory

variable {s r : Finset ℝ} {m n : ℝ → ℝ} {θ T δ p L J K ϑ : ℝ}

private theorem band_later_middle (hm : ∀ i ∈ s, 0 < m i) (hn : ∀ i ∈ r, 0 < n i)
    (hs : 0 ∈ s) (hr : 0 ∈ r) (hθ : 0 < θ) (hϑ : 0 < ϑ)
    (hlo : ϑ/2 ≤ θ) (hL : 0 ≤ L) (hK : 0 < K) (hJ : J + log K ≤ L/2)
    (hmass : ∑ i ∈ s, m i ≤ K) (hT : exp (-(3*L/ϑ)) ≤ T)
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (h : ∃ f : ℝ → ℝ, Set.InjOn f {i | i ∈ s ∧ |i| ≤ 3*T/4} ∧
      ∀ i ∈ s, |i| ≤ 3*T/4 → f i ∈ r ∧ |f i-i| ≤ p ∧ log (m i) - log (n (f i)) ≤ δ)
    (u : Bias) {v : ℝ} (hv : v ≤ L+J) :
    log (capLength T (firstCrossing hn hr hθ u v)) -
      log (capLength T (firstCrossing hm hs hθ u v)) ≤ δ/θ + 4*p*exp (3*L/ϑ) := by
  obtain ⟨f,hf,H⟩ := h
  refine band_later_log hm hn hs hr hθ hϑ hlo hL hK hJ hmass hT hp hδ u hv ?_
  intro t ht ht' _
  have small (i : ℝ) (ha : -u.val*t ≤ i) (hb : i ≤ (1-u.val)*t) : |i| ≤ 3*T/4 := by
    exact abs_le.mpr ⟨by linarith only [ha,ht',mul_le_mul_of_nonneg_right u.property.2 ht.le],
      by linarith only [hb,ht',mul_le_mul_of_nonneg_right u.property.1 ht.le]⟩
  refine ⟨f,hf.mono ?_,fun i hi ha hb => H i hi (small i ha hb)⟩
  intro i hi
  obtain ⟨hi,ha,hb⟩ := mem_filter.mp (mem_coe.mp hi)
  exact ⟨hi,small i ha hb⟩

theorem band_later_phi {S : Set E3} {W : E3 → ℝ} {x y a b : E3}
    {k : ℝ → ℝ} (hk : Continuous k) (hsup : Function.support k ⊆ Set.Icc (-1) 1)
    (hnn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) (hj : 0 < J)
    (hθ : 0 < θ) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) (hlo : ϑ/2 ≤ θ)
    (hL : 0 ≤ L) (hK : 0 < K) (hJ : J + log K ≤ L/2) (hp : 0 ≤ p) (hδ : 0 ≤ δ) :
    let T := bandLength L
    let s := bandSupport S x a T
    let r := bandSupport S y b T
    let m := bandMass W x a
    let n := bandMass W y b
    (∀ i ∈ s, 0 < m i) → (∀ i ∈ r, 0 < n i) → 0 ∈ s → 0 ∈ r →
    ∑ i ∈ s, m i ≤ K →
    (∃ f : ℝ → ℝ, Set.InjOn f {i | i ∈ s ∧ |i| ≤ 3*T/4} ∧
      ∀ i ∈ s, |i| ≤ 3*T/4 → f i ∈ r ∧ |f i-i| ≤ p ∧ log (m i) - log (n (f i)) ≤ δ) →
    bandPhi S W k θ L J y b - bandPhi S W k θ L J x a ≤
      θ * (δ/θ + 4*p*exp (3*L/ϑ)) := by
  intro T s r m n hm hn hs hr hms hxy
  have ht : 0 < T := exp_pos _
  have hT : exp (-(3*L/ϑ)) ≤ T := by
    refine exp_le_exp.mpr ?_
    rw [← neg_div,div_le_iff₀ hϑ]
    linarith only [hL,mul_le_mul_of_nonneg_left hϑ' hL]
  let g := scaledKernel k L J
  have hg := continuous_scaledKernel hk L J
  have hg' := scaledKernel_support hsup hj L
  have h1 := (integral_scaledKernel hj k L).trans hone
  have h0 := scaledKernel_nonneg hnn hj L
  let F := fun z : Bias × ℝ => g z.2 * log (capLength T (firstCrossing hm hs hθ z.1 z.2))
  let G := fun z : Bias × ℝ => g z.2 * log (capLength T (firstCrossing hn hr hθ z.1 z.2))
  let D := δ/θ + 4*p*exp (3*L/ϑ)
  have hf : Integrable F (biasMeasure.prod volume) :=
    integrable_log_firstCrossing hm hs hθ (WithTop.coe_pos.mpr ht) hg hg'
  have hg₁ : Integrable G (biasMeasure.prod volume) :=
    integrable_log_firstCrossing hn hr hθ (WithTop.coe_pos.mpr ht) hg hg'
  have hgi : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hg')
  have he : Integrable (fun z : Bias × ℝ => g z.2 * D) (biasMeasure.prod volume) :=
    (hgi.mul_const D).comp_snd biasMeasure
  have he' : (∫ z : Bias × ℝ, g z.2 * D ∂biasMeasure.prod volume) = D := by
    rw [integral_prod _ he]
    change ∫ v, g v = 1 at h1
    simp only [integral_mul_const,h1,one_mul,integral_const,probReal_univ,one_smul]
  have h : (∫ z, G z - F z ∂biasMeasure.prod volume) ≤ D := by
    refine (integral_mono (hg₁.sub hf) he ?_).trans_eq he'
    intro z
    change G z - F z ≤ g z.2 * D
    unfold F G
    by_cases hz : g z.2 = 0
    · simp [hz]
    have hv := (hg' hz).2
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (band_later_middle hm hn hs hr hθ hϑ hlo hL hK hJ hms hT hp hδ hxy z.1 hv) (h0 _)
  rw [integral_sub hg₁ hf,integral_prod _ hf,integral_prod _ hg₁] at h
  have hx : bandPhi S W k θ L J x a = _ :=
    (logAverage_eq_integral_cumulative hm hs hθ ht hg hg' h1).symm
  have hy : bandPhi S W k θ L J y b = _ :=
    (logAverage_eq_integral_cumulative hn hr hθ ht hg hg' h1).symm
  rw [hx,hy,logAverage,logAverage,add_sub_add_left_eq_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left h hθ.le

end RemovableSingularityLean.Weights
