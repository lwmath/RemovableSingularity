/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentArea
public import RemovableSingularityLean.Weights.BandLabelMass
public import RemovableSingularityLean.Weights.BandJumpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height energy on a physical annulus

§7. The average of the squared height
gradients uses the same weights as the averaged height field.
Its change of units cancels the area factor in radial measure.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Real MeasureTheory LocalGeometry OneSidedCurvature OrderedLine
open scoped ENNReal

local notation "μ" => surfaceMeasure E3

theorem band_moment_z_square_bound {S : Set E3} {x : E3} {p n : E3 → E3}
    {M θ T L B K : ℝ} {δ : ℕ → ℝ} {i : ℕ} {s : Finset ℝ}
    {a : ℝ → E3 → ℝ} {W : E3 → ℝ} {k : ℝ → ℝ}
    {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hf : bandFrame S M δ i x p n s a) (hw : ∀ z ∈ countDomain S M δ i, 0 < W z)
    (hk : Continuous k) (hi : Integrable k) (hs : Function.support k ⊆ Iic L)
    (hone : ∫ v, k v = 1) (hθ : 0 < θ) (hT : 0 < T) (hk0 : ∀ v, 0 ≤ k v)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hp : ∀ v, 0 ≤ P v v ∧ P v v ≤ K*‖v‖^2) :
    let d := relativeCurvatureRadius S x
    let Y := fun y => bandRaise x (bandHeightForm p a x y)
    let m := fun y => bandMass W (p x) (n x) (a y x)
    let A := ∫ u, bandA k θ s 0 (fun y => a y x) m T Y u ∂biasMeasure
    let av := fun E : ℝ → ℝ => ∫ u, bandA k θ s 0 (fun y => a y x) m T E u ∂biasMeasure
    0 < d → (∀ y ∈ s, y ≠ 0 → d * ‖Y y‖ ≤ B) →
      d * ‖A‖ ≤ B ∧ av (fun _ => 1) ∈ Icc (0:ℝ) 1 ∧
        av (fun y => P (Y y) (Y y)) ∈ Icc (0:ℝ) (K*B^2/d^2) := by
  intro d Y m A av hd hy
  let c := fun y => bandLabelAverage s W p n a k θ T y x
  let I := s.filter (fun y => y ≠ 0)
  have he (f : ℝ → ℝ) : av f = ∑ y ∈ I, c y * f y :=
    (band_label_sum hf hw hk hi hs hone hθ hT hk0 f).symm
  obtain ⟨hc,hm⟩ := band_label_mass hf hw hk hi hs hone hθ hT hk0
  have hn (y) (h : y ∈ I) : 0 ≤ c y :=
    hc y (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  have h₀ (y) (h : y ∈ I) : ‖Y y‖ ≤ B/d :=
    (le_div_iff₀' hd).mpr (hy y (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
  refine ⟨?_,?_,?_⟩
  · rw [← le_div_iff₀' hd]
    have hA : A = ∑ y ∈ I, c y • Y y := (band_label_sum hf hw hk hi hs hone hθ hT hk0 Y).symm
    rw [hA]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ y ∈ I, ‖c y • Y y‖ ≤ ∑ y ∈ I, c y * (B/d) := by
      refine Finset.sum_le_sum fun y h => ?_
      rw [norm_smul,Real.norm_of_nonneg (hn y h)]
      exact mul_le_mul_of_nonneg_left (h₀ y h) (hn y h)
    rw [← Finset.sum_mul] at hsum
    exact hsum.trans (mul_le_of_le_one_left (by positivity) hm)
  · rw [he]
    simp only [mul_one]
    exact ⟨Finset.sum_nonneg hn,hm⟩
  rw [he]
  refine ⟨Finset.sum_nonneg (fun y h => mul_nonneg (hn y h) (hp _).1),?_⟩
  calc
    _ ≤ ∑ y ∈ I, c y*(K*B^2/d^2) := by
      refine Finset.sum_le_sum fun y h => mul_le_mul_of_nonneg_left ?_ (hn y h)
      refine (hp _).2.trans ?_
      rw [mul_div_assoc,← div_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h₀ y h) _) hK
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hm

theorem band_moment_z_square_area {U V S : Set E3} {R K A : ℝ} {W q χ w s : E3 → ℝ}
    {ψ : ℝ → ℝ} (hR : 0 < R) (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hx : ∀ x ∈ U, 0 < ‖x‖) (hW : ∀ x ∈ U, 0 < W x) (hψ : ∀ t, 0 ≤ ψ t)
    (hq : Measurable q)
    (hz : ∀ y ∈ V, R • y ∉ U → χ y = 0) :
    let a := fun x : E3 => R⁻¹ • x
    let u := fun x => V.indicator χ (a x)
    let d := relativeCurvatureRadius S
    let f := fun y => χ y * √(w y * ψ (s y))
    let g := fun y => (R/‖R • y‖)^2 * q (R • y)
    let Y := fun x => u x^2*W x*ψ (s (a x))*q x
    (∀ x ∈ U, u x ≠ 0 → w (a x) = W x ∧ 0 < s (a x) ∧ s (a x) ≤ A*(‖x‖/R)*d x ∧
      0 < d x ∧ q x ∈ Icc (0:ℝ) (K/d x^2)) →
    AEStronglyMeasurable f ((μ).restrict V) →
    IntegrableOn (fun y => (f y/s y)^2) V μ →
      (∀ y ∈ V, f y ≠ 0 → 0 ≤ g y ∧ s y^2 * g y ≤ A^2*K) ∧
      IntegrableOn (fun y => f y^2*g y) V μ ∧ IntegrableOn Y U radialMeasure ∧
      (∫ x in U, Y x ∂radialMeasure) = ∫ y in V, f y^2*g y ∂μ := by
  intro a u d f g Y hscale hf hi
  have hpt (y) (hy : y ∈ V) (hne : f y ≠ 0) : 0 < s y ∧ 0 ≤ g y ∧ s y^2*g y ≤ A^2*K := by
    have hc : χ y ≠ 0 := left_ne_zero_of_mul hne
    have h : R • y ∈ U := by
      by_contra h
      exact hc (hz y hy h)
    have ha : a (R • y) = y := inv_smul_smul₀ hR.ne' _
    have hu' : u (R • y) ≠ 0 := by rwa [show u (R • y) = χ y by unfold u; rw [ha,indicator_of_mem hy]]
    obtain ⟨_,hs,hs',hd,hq'⟩ := hscale _ h hu'
    rw [ha] at hs hs'
    have h₀ := hx _ h
    refine ⟨hs,mul_nonneg (sq_nonneg _) hq'.1,?_⟩
    unfold g
    refine (mul_le_mul (pow_le_pow_left₀ hs.le hs' 2)
      (mul_le_mul_of_nonneg_left hq'.2 (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) hq'.1) (sq_nonneg _)).trans_eq ?_
    field_simp
  have hg : Measurable g := by
    have h : Measurable (fun y : E3 => R • y) := (Homeomorph.smulOfNeZero R hR.ne').continuous.measurable
    exact (measurable_const.div h.norm).pow_const 2 |>.mul (hq.comp h)
  have hint : IntegrableOn (fun y => f y^2*g y) V μ := by
    refine (hi.const_mul (A^2*K)).mono'
      ((hf.aemeasurable.pow_const 2).mul hg.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hv] with y hy
    by_cases h : f y = 0
    · simp [h]
    obtain ⟨hs,hg',hg''⟩ := hpt y hy h
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hg')]
    exact (show f y^2*g y = (f y/s y)^2*(s y^2*g y) by field_simp).le.trans
      ((mul_le_mul_of_nonneg_left hg'' (sq_nonneg _)).trans_eq (mul_comm _ _))
  refine ⟨fun y hy h => (hpt y hy h).2,hint,band_moment_area hR hu hv hx hint ?_ ?_⟩
  · exact fun y hy h => by simp [f,hz y hy h]
  intro x hx'
  have hx₀ := hx x hx'
  change _ = (‖x‖/R)^2 * V.indicator (fun y => f y^2*g y) (a x)
  by_cases h : a x ∈ V
  · rw [indicator_of_mem h]
    unfold Y u
    rw [indicator_of_mem h]
    by_cases h' : χ (a x) = 0
    · simp [f,h']
    have hu' : u x ≠ 0 := by rwa [show u x = χ (a x) by unfold u;rw [indicator_of_mem h]]
    have hw := (hscale x hx' hu').1
    change _ = (‖x‖/R)^2*(f (a x)^2*g (a x))
    unfold f g
    rw [mul_pow,hw,sq_sqrt (mul_nonneg (hW x hx').le (hψ _)),
      show R • a x = x from smul_inv_smul₀ hR.ne' _]
    field_simp
  simp [Y,u,h]

end RemovableSingularityLean.Weights