/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAbsorb
public import RemovableSingularityLean.Weights.BandMomentComparison
public import RemovableSingularityLean.Weights.BandMomentCutoff
public import RemovableSingularityLean.Weights.BandStepCosts
public import RemovableSingularityLean.Weights.BandIterate
import Mathlib.Tactic.Positivity

/-!
# Finite induction for the normalized weights

§6 and §7. This implementation lemma takes the
annular geometry and the Z, sign, lower and test inequalities as inputs.
At step i+1 the first test can use the moments only through i and the
count costs through the construction of the new weight. The resulting
bound uses only the fixed comparison and test constants.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Metric MeasureTheory OneSidedCurvature LocalGeometry
open scoped ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {δ : ℕ → ℝ} {M η α ε J c β a ξ C L A K C₁ H τ : ℝ}
  {φ k : ℝ → ℝ} {N : ℕ}

theorem band_moment_induction (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hd : ∀ l, 0 < δ l) (hM : 0 ≤ M)
    (hξ : 0 < ξ) (hg : 4 * ξ < min (1 - β^2) (a / 2) / 2)
    (hC : 0 ≤ C) (hsmall : L * η^2 ≤ ξ) :
    let W := bandIterate S α ε M δ k J c
    let V := countInterior S M δ
    let f := fun j => bandMomentDensity S (W j) φ η M δ j
    let K₁ := A^2 * exp (η*A) * (12*C / min (1 - β^2) (a / 2) / η^2)
    let costs := fun i => bandStepCosts S M δ i (initialWeight S α ε M) (W i)
      k α J c φ η C₁ H τ
    K₁ ≤ K →
    (∀ j ≤ N, IntegrableOn (W j) (countCore S M δ j) radialMeasure ∧
      ∀ x ∈ countDomain S M δ j, 0 < W j x) →
    (∀ i < N, (∀ l ≤ i, 0 < l → IntegrableOn (f l) (V l) radialMeasure ∧
        (∫ x in V l, f l x ∂radialMeasure) ≤ K) → costs i) →
    (∀ i < N, (∀ l ≤ i, 0 < l → IntegrableOn (f l) (V l) radialMeasure ∧
        (∫ x in V l, f l x ∂radialMeasure) ≤ K) →
      (∀ l ≤ i, costs l) →
      let j := i+1
      ∃ (χ : E3 → ℝ) (F : Finset ℕ) (u s : ℕ → E3 → ℝ) (R : ℕ → ℝ)
        (B T Z X P D : ℝ),
        let U := countCore S M δ j
        let t := bandCutoff (δ (j+1)*M)/1000
        let g := fun n => bandAnnularMomentDensity (W j) (u n) (s n) φ η t (R n)
        let m := ∑ n ∈ F, ∫ x in U, g n x ∂radialMeasure
        ContinuousOn χ U ∧ (∀ x ∈ U, χ x ^ 2 ≤ 1) ∧ (∀ x ∈ V j, χ x = 1) ∧
        (∀ x ∈ U, χ x ^ 2 = ∑ n ∈ F, (u n x)^2) ∧
        (∀ x ∈ U, ∀ n ∈ F, u n x ≠ 0 →
          let d := relativeCurvatureRadius S x
          0 < s n x ∧ s n x ≤ A*(‖x‖ / R n)*d ∧ |log d - log (s n x)| ≤ A) ∧
        (∀ n ∈ F, IntegrableOn (g n) U radialMeasure) ∧
        0 ≤ B ∧ 0 ≤ T ∧ D^2 = Z + X - 2*P ∧
        Z ≤ β^2*B + ξ * (B + η^2*m) + C ∧
        3/4 * X + a*η*T ≤ P + ξ/4 * (B + η^2*m) + C ∧
        a*η^2*m ≤ X + L*η^2 * (B + η^2*m) + C ∧
        B ≤ √B * D + ξ * (B + η^2*m + η*T) + C) →
    (∀ i < N, costs i) ∧
    ∀ j ≤ N, 0 < j →
      let g := fun x => W j x * relativeCurvatureRadius S x ^ (-(2 + η/2))
      IntegrableOn (f j) (V j) radialMeasure ∧
      (∫ x in V j, f j x ∂radialMeasure) ≤ K₁ ∧
      IntegrableOn g (V j) radialMeasure ∧
      (∫ x in V j, g x ∂radialMeasure) ≤ K₁ ∧
      ∀ s ≥ bandCutoff (δ (j+1)*M)/1000,
        bandPsi φ η (bandCutoff (δ (j+1)*M)/1000) s = s ^ (-η) := by
  intro W V f K₁ costs hK hall hcost hfirst
  have hind (j : ℕ) (hj : j ≤ N) (hj' : 0 < j) :
      let g := fun x => W j x * relativeCurvatureRadius S x ^ (-(2 + η/2))
      IntegrableOn (f j) (V j) radialMeasure ∧
      (∫ x in V j, f j x ∂radialMeasure) ≤ K₁ ∧
      IntegrableOn g (V j) radialMeasure ∧
      (∫ x in V j, g x ∂radialMeasure) ≤ K₁ := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain _|i := j
      · exact (Nat.not_lt_zero _ hj').elim
      have hold : ∀ l ≤ i, 0 < l → IntegrableOn (f l) (V l) radialMeasure ∧
          (∫ x in V l, f l x ∂radialMeasure) ≤ K := by
        intro l hli hpos
        have hlt : l < i+1 := Nat.lt_succ_of_le hli
        have h := ih l hlt (hlt.le.trans hj) hpos
        exact ⟨h.1,h.2.1.trans hK⟩
      have hprefix : ∀ l ≤ i, costs l := fun l hli =>
        hcost l (lt_of_le_of_lt hli hj) fun m hml => hold m (hml.trans hli)
      obtain ⟨χ,F,u,s,R,B,T,Z,X,P,D,hχ,hχ',hone,hpart,hscale,hint,hB,hT,
        hid,hZ,hsign,hlower,htest⟩ := hfirst i hj hold hprefix
      obtain ⟨hiw,hw⟩ := hall (i+1) hj
      obtain ⟨hif,hf,hcomp,hi₂,h₂⟩ := band_moment_cutoff hs hp hc hmon hl hr hη hj'
        (mul_nonneg (hd _).le hM) hw hiw hχ hχ' hone
      have hm := count_core_measurable hs hp M δ (i+1)
      have hw' (x) (hx : x ∈ countCore S M δ (i+1)) :=
        hw x (count_core_subset S M δ (i+1) hx)
      have hv := band_moment_comparison hc hmon hl hr hη hj' hm hw' hpart hscale hif hint
      let t := bandCutoff (δ (i+1+1)*M)/1000
      let w := fun n => bandAnnularMomentDensity (W (i+1)) (u n) (s n) φ η t (R n)
      have hm' : 0 ≤ ∑ n ∈ F, ∫ x in countCore S M δ (i+1), w n x ∂radialMeasure := by
        refine Finset.sum_nonneg fun n hn => setIntegral_nonneg hm ?_
        intro x hx
        unfold w bandAnnularMomentDensity
        by_cases hu : u n x = 0
        · simp [hu]
        have hs' := (hscale x hx n hn hu).1
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (hw' x hx).le) (sq_nonneg _)) (rpow_nonneg hs'.le _)) (exp_pos _).le
      have hsq := band_moment_square hB hm' hC hsmall hid hsign hlower
      have hbound := (band_moment_absorb hB hm' hT hη hξ hg hZ hsq htest).2
      have hnew := hcomp.trans (hv.trans (mul_le_mul_of_nonneg_left hbound
        (mul_nonneg (sq_nonneg A) (exp_pos _).le)))
      exact ⟨hf,hnew,hi₂,h₂.trans hnew⟩
  constructor
  · intro i hi
    refine hcost i hi ?_
    intro l hl hl'
    have h := hind l (hl.trans hi.le) hl'
    exact ⟨h.1,h.2.1.trans hK⟩
  intro j hj hj' g
  obtain ⟨hf,hf',hi₂,h₂⟩ := hind j hj hj'
  exact ⟨hf,hf',hi₂,h₂,fun _ hu => band_psi_full hc hmon hl hr hη
    (div_pos (exp_pos _) (by norm_num)) hu⟩

end RemovableSingularityLean.Weights
