/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentResidual
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smallness of the first residual over the annuli

§7. Use the actual mixed term and the
exceptional-set integral with the same level weight. No measurability
of the exceptional set is required. The tolerance precedes the
choice of bandwidth and the counting parameter.
-/

public section

namespace RemovableSingularityLean.Weights

open Real MeasureTheory Set LocalGeometry OneSidedCurvature
open scoped ENNReal ContDiff

local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

theorem band_moment_rare_error {U B : Set E3} {g T : E3 → ℝ} {a τ : ℝ}
    (hu : MeasurableSet U) (hi : IntegrableOn g U radialMeasure)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hw : (∫⁻ x in U ∩ B, E (T x) ∂radialMeasure) ≤ E τ)
    (h : ∀ᵐ x ∂radialMeasure.restrict U, g x ≤ a * B.indicator T x) :
    (∫ x in U, g x ∂radialMeasure) ≤ a * τ := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hτ)).mp
  have hn : 0 ≤ᵐ[radialMeasure.restrict U] (fun x => max (g x) 0) :=
    ae_of_all _ fun _ => le_max_right _ _
  refine (ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi.pos_part hn,ENNReal.ofReal_mul ha]
  have hB := lintegral_indicator_le («μ» := radialMeasure.restrict U) (fun x => E (T x)) B
  rw [Measure.restrict_restrict' hu,inter_comm] at hB
  refine le_trans ?_ (mul_le_mul_right (hB.trans hw) (E a))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with x hx
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
  refine max_le ((ENNReal.ofReal_le_ofReal hx).trans ?_) bot_le
  rw [ENNReal.ofReal_mul ha]
  by_cases hb : x ∈ B <;> simp [hb]

private theorem band_moment_residual_cap {d p s r K H A m a β : ℝ} {B : Set E3} {x : E3}
    (hd : 0 < d) (hs : 0 < s) (hcomp : s ≤ A*p*d)
    (hH : 0 ≤ H) (ha : a ≤ 2) (hβ : β ∈ Icc (0:ℝ) 1) (hm : β*|m| ≤ K/d^2)
    (h : |p^2*r| ≤ a/d^2 + B.indicator (fun _ => H/d^2) x + |m|) :
    |p^2*(|r| + β*s^2*|r|^2)| ≤ (1 + A^2*(2+H+K)) *
      (a*d^(-2:ℝ) + H*B.indicator (fun _ => d^(-2:ℝ)) x + |m|) := by
  have hh : B.indicator (fun _ => H/d^2) x ≤ H/d^2 := by
    by_cases h : x ∈ B
    · simp [h]
    rw [indicator_of_notMem h]
    positivity
  have hb := hβ.1
  have he : β*|p^2*r| ≤ (2+H+K)/d^2 := by
    refine (mul_le_mul_of_nonneg_left h hb).trans ?_
    rw [mul_add,add_div,add_div]
    refine add_le_add ?_ hm
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right ha (sq_nonneg _)) hh) hb).trans
      (mul_le_of_le_one_left (by positivity) hβ.2)
  have hc : β*(s^2*|r|) ≤ A^2*(2+H+K) := calc
    _ ≤ β*((A*p*d)^2*|r|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hcomp 2) (abs_nonneg _)) hb
    _ = A^2*d^2*(β*|p^2*r|) := by rw [abs_mul,abs_of_nonneg (sq_nonneg p)];ring
    _ ≤ A^2*d^2*((2+H+K)/d^2) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = A^2*(2+H+K) := by field_simp
  have hu := add_le_add (le_refl 1) hc
  calc
    _ = (1+β*(s^2*|r|))*|p^2*r| := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg p),
        abs_of_nonneg (show 0 ≤ |r| + β*s^2*|r|^2 by positivity),
        abs_mul,abs_of_nonneg (sq_nonneg p)]
      ring
    _ ≤ _ := mul_le_mul hu (h.trans_eq (by
      rw [rpow_neg hd.le,rpow_two]
      by_cases h' : x ∈ B <;> simp [h',div_eq_mul_inv])) (abs_nonneg _) ((show 0 ≤ 1+β*(s^2*|r|) by positivity).trans hu)

/-- The measured first residual in the exact annular units used by the
cell test. The tolerance τ controls the mixed and rare integrals and
the two small terms of the edge estimate. Choose β = 0 for the cell
test and β = 1 for the squared term in the div–curl bound. -/
theorem band_moment_residual_sum {η t A H K : ℝ} (hη : 0 < η) (ht : 0 < t)
    (hA : 0 < A) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {S B : Set E3} {δ : ℕ → ℝ} {M C J ε β : ℝ} {j : ℕ}
      {χ W m : E3 → ℝ} {φ : ℝ → ℝ} {N : Finset ℕ}
      {V : ℕ → Set E3} {R : ℕ → ℝ} {w c s r : ℕ → E3 → ℝ},
    ContDiff ℝ ∞ φ → Monotone φ → (∀ x, x ≤ -1 → φ x = 0) →
    (∀ x, 0 ≤ x → φ x = 1) → 0 < j → C/J ≤ τ → ε ≤ τ → β ∈ Icc (0:ℝ) 1 →
    let U := countCore S M δ j
    let d := relativeCurvatureRadius S
    let t₀ := bandCutoff (δ (j+1)*M)/1000
    let ψ := bandPsi φ η t₀
    let T := fun x => χ x^2 * bandMomentDensity S W φ η M δ j x
    let Y := fun x => χ x^2 * W x * ψ (d x) * |m x|
    let a := fun n (x : E3) => (R n)⁻¹ • x
    let u := fun n x => (V n).indicator (c n) (a n x)
    let f := fun n y => c n y * √(w n y * ψ (s n y))
    let v := fun n y => |r n y| + β*s n y^2*|r n y|^2
    let g := fun n => bandAnnularMomentDensity W (u n) (s n ∘ a n) φ η t₀ (R n)
    let b := ∫ x in U, T x ∂radialMeasure
    MeasurableSet U → (∀ x ∈ U, 0 < W x) →
    (∀ n ∈ N, 0 < R n ∧ MeasurableSet (V n) ∧ (∀ y ∈ V n, R n • y ∉ U → c n y = 0) ∧
      (∀ x ∈ U, u n x ≠ 0 → w n (a n x) = W x) ∧
      IntegrableOn (fun y => f n y^2 * v n y) (V n) μ ∧ IntegrableOn (g n) U radialMeasure) →
    (∀ x ∈ U, χ x^2 = ∑ n ∈ N, u n x^2) →
    (∀ x ∈ U, ∀ n ∈ N, u n x ≠ 0 → 0 < s n (a n x) ∧
      s n (a n x) ≤ A*(‖x‖/R n)*d x ∧ |log (d x)-log (s n (a n x))| ≤ A) →
    IntegrableOn T U radialMeasure → IntegrableOn Y U radialMeasure →
    (∫ x in U, Y x ∂radialMeasure) ≤ τ*(b+1) →
    (∫⁻ x in U ∩ B, E (W x * d x ^ (-2:ℝ) * (χ x^2 * ψ (d x))) ∂radialMeasure) ≤ E τ →
    (∀ᵐ x ∂radialMeasure.restrict U, ∀ n ∈ N, u n x ≠ 0 →
      β*|m x| ≤ K/(d x)^2 ∧
      |(‖x‖/R n)^2 * r n (a n x)| ≤ (C/J+ε)/(d x)^2 +
        B.indicator (fun _ => H/(d x)^2) x + |m x|) →
    (∑ n ∈ N, ∫ y in V n, f n y^2 * v n y ∂μ) ≤
      t*η^2*(∑ n ∈ N, ∫ x in U, g n x ∂radialMeasure) + 1 := by
  obtain ⟨τ₀,hτ₀,hbudget⟩ := band_moment_residual_budget hη ht hA hH
  let D₀ := 1 + A^2*(2+H+K)
  have hD₀ : 0 < D₀ := by unfold D₀; positivity
  let τ := min 1 (τ₀/D₀)
  have hτ : 0 < τ := lt_min one_pos (div_pos hτ₀ hD₀)
  have hτ' : D₀*τ ≤ τ₀ := (le_div_iff₀' hD₀).mp (min_le_right _ _)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  refine ⟨τ,hτ,?_⟩
  intro S B δ M C J ε β j χ W m φ N V R w c s r hc hmon hl hr hj hJ hε hβ
    U d t₀ ψ T Y a u f v g b hU hW hs hpart hscale hT hY hmix hrare hedge
  let L := D₀*exp (η*A)
  have hL : 0 < L := mul_pos hD₀ (exp_pos _)
  let P := fun n x => u n x^2 * W x * ψ (s n (a n x)) * |(‖x‖/R n)^2 * v n (a n x)|
  have hP (n) (hn : n ∈ N) : IntegrableOn (P n) U radialMeasure ∧
      (∫ x in U, P n x ∂radialMeasure) = ∫ y in V n, f n y^2 * v n y ∂μ := by
    obtain ⟨hR,hv,hz,hw,hi,_⟩ := hs n hn
    have hβ₀ := hβ.1
    have hv' (y) : |v n y| = v n y := abs_of_nonneg (by unfold v; positivity)
    have hi' : IntegrableOn (fun y => f n y^2 * |v n y|) (V n) μ := by
      simpa only [hv'] using hi
    have h := band_moment_residual_area (η := η) (t := t₀) (s := s n) φ (v n) hR hU hv
      (fun _ h => h.1.2.1) hW hz hw hi'
    simpa only [hv'] using h
  let Q := fun x => (∑ n ∈ N, P n x) - L*((C/J+ε)*T x + Y x)
  have hi (n) (hn : n ∈ N) := (hP n hn).1
  have hQ : IntegrableOn Q U radialMeasure :=
    (integrable_finsetSum N hi).sub (((hT.const_mul _).add hY).const_mul L)
  have hd (x) (hx : x ∈ U) : 0 < d x := lt_trans (exp_pos _) (hx.2.resolve_left hj.ne')
  have hT' (x) : T x = W x * d x ^ (-2:ℝ) * (χ x^2 * ψ (d x)) := by
    change χ x^2 * (W x * d x ^ (-2:ℝ) * ψ (d x)) = _
    ring
  have hb : 0 ≤ b := setIntegral_nonneg hU fun x hx => by
    rw [hT']
    have hv : 0 < ψ (d x) := exp_pos _
    have := hW x hx
    have := hd x hx
    positivity
  have hrare' : (∫⁻ x in U ∩ B, E (T x) ∂radialMeasure) ≤ E τ := by
    simpa only [hT'] using hrare
  have hq : (∫ x in U, Q x ∂radialMeasure) ≤ L*H*τ := by
    refine band_moment_rare_error hU hQ (mul_nonneg hL.le hH) hτ.le hrare' ?_
    filter_upwards [hedge,ae_restrict_mem hU] with x hx hx'
    let D := (C/J+ε)*d x^(-2:ℝ) + H*B.indicator (fun _ => d x^(-2:ℝ)) x + |m x|
    have hp (n) (hn : n ∈ N) : P n x ≤ L*(u n x^2 * W x * ψ (d x))*D := by
      by_cases h : u n x = 0
      · simp [P,h]
      obtain ⟨hh,hs',hh'⟩ := hscale x hx' n hn h
      have hv : 0 < ψ (s n (a n x)) := exp_pos _
      have hlog : ψ (s n (a n x)) ≤ exp (η*A)*ψ (d x) :=
        band_psi_log_ratio hc hmon hl hr hη hh (hd x hx') (by rwa [abs_sub_comm]) t₀
      obtain ⟨hm,he⟩ := hx n hn h
      have hh₁ := band_moment_residual_cap (hd x hx') hh hs' hH
        (by linarith only [hJ,hε,hτ₁]) hβ hm he
      rw [show L*(u n x^2 * W x * ψ (d x))*D =
        u n x^2 * W x * (exp (η*A)*ψ (d x))*(D₀*D) by unfold L;ring]
      have hpos := mul_nonneg (sq_nonneg (u n x)) (hW x hx').le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hpos) hh₁ (abs_nonneg _)
        (mul_nonneg hpos (hv.le.trans hlog))
    have h := Finset.sum_le_sum hp
    rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_mul,← hpart x hx'] at h
    apply sub_le_iff_le_add.mpr
    refine h.trans_eq ?_
    unfold D Y
    by_cases hz : x ∈ B
    · rw [indicator_of_mem hz,indicator_of_mem hz,hT']
      ring
    rw [indicator_of_notMem hz,indicator_of_notMem hz,hT']
    ring
  have hcomp := band_moment_comparison hc hmon hl hr hη hj hU hW hpart
    (s := fun n => s n ∘ a n) (R := R) hscale hT (fun n hn => (hs n hn).2.2.2.2.2)
  let m₀ := ∑ n ∈ N, ∫ x in U, g n x ∂radialMeasure
  have hm₀ : 0 ≤ m₀ := nonneg_of_mul_nonneg_right (hb.trans hcomp) (by positivity)
  have hm' : D₀*(∫ x in U, Y x ∂radialMeasure) ≤ τ₀*(b+1) := by
    refine (mul_le_mul_of_nonneg_left hmix hD₀.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hτ' (by positivity)
  have hcost := hbudget hb hm₀ hcomp hm' hτ'
    (show D₀*(C/J+ε) ≤ 2*τ₀ by
      linarith only [hτ',mul_le_mul_of_nonneg_left hJ hD₀.le,mul_le_mul_of_nonneg_left hε hD₀.le])
  have hi' : IntegrableOn (fun x => L*((C/J+ε)*T x + Y x)) U radialMeasure :=
    ((hT.const_mul (C/J+ε)).add hY).const_mul L
  unfold Q at hq
  rw [integral_sub (integrable_finsetSum N hi) hi',
    integral_finsetSum N hi,integral_const_mul,integral_add (hT.const_mul _) hY,
    integral_const_mul] at hq
  have he : (∑ n ∈ N, ∫ x in U, P n x ∂radialMeasure) =
      ∑ n ∈ N, ∫ y in V n, f n y^2 * v n y ∂μ :=
    Finset.sum_congr rfl fun n hn => (hP n hn).2
  rw [← he]
  change (∑ n ∈ N, ∫ x in U, P n x ∂radialMeasure) ≤ t*η^2*m₀ + 1
  unfold b at hcost
  unfold L at hq
  linarith only [hq,hcost]

end RemovableSingularityLean.Weights