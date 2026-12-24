/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.OrderedLine.EdgeCancellation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weights for the endpoint cancellation estimates

Appendix. The original conservation identity bounds the
mass of the right-entry densities, even with a cutoff. We apply Cauchy's
inequality to the second term with exactly this measure.
-/

public section

open Finset MeasureTheory Real
open scoped InnerProductSpace

namespace RemovableSingularityLean.OrderedLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Finset ℝ} {m k : ℝ → ℝ} {x y ξ θ L J C d ℓ : ℝ} {u : Bias}

/-- The density of the paper's measure `k(U) ds / σ` during one entry. -/
@[expose] noncomputable def bandDensity (k : ℝ → ℝ) (θ t ℓ d : ℝ) : ℝ :=
  k (-log (d + ℓ) - θ * log t) / (d + ℓ)

variable (hm : ∀ z ∈ s, 0 < m z) (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y)
  (hu : Set.InjOn (fun z => entryTime x z u) s)
  (hξ : ξ ∈ Set.Ioo (massStart s m x) (massStart s m x + m x))

theorem norm_entryKernel_le {v : E} (hv : ‖v‖ ≤ 1) (hp : ∀ z, 0 ≤ k z)
    (hK : ∀ z, k z ≤ C / J) (θ t : ℝ) (hd : 0 < d) (hl : 0 < ℓ) :
    ‖entryKernel k θ t ℓ v d‖ ≤ C / J := by
  rw [entryKernel, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (hp _) (div_nonneg hd.le (add_pos hd hl).le))]
  exact (mul_le_of_le_one_right (mul_nonneg (hp _) (div_nonneg hd.le (add_pos hd hl).le))
    hv).trans ((mul_le_of_le_one_right (hp _)
    ((div_le_one (add_pos hd hl)).mpr (le_add_of_nonneg_right hl.le))).trans (hK _))

theorem integrable_bandDensity (hk : Continuous k) (θ t : ℝ)
    (hr : 0 < rightBase s m y ξ) (hl : 0 < ℓ) :
    IntegrableOn (bandDensity k θ t ℓ) (entryBand s m y ξ) := by
  let I := Set.Icc (rightBase s m y ξ) (rightBase s m y ξ + m y)
  have hc : ContinuousOn (fun d => d + ℓ) I := continuousOn_id.add continuousOn_const
  have hn : ∀ d ∈ I, d + ℓ ≠ 0 := fun _ hd => (add_pos (hr.trans_le hd.1) hl).ne'
  exact ((hk.comp_continuousOn ((hc.log hn).neg.sub continuousOn_const)).div hc hn).integrableOn_Icc
    |>.mono_set Set.Ico_subset_Icc_self

include hm hx hy hxy hu hξ in
theorem integral_bandDensity (k : ℝ → ℝ) (θ : ℝ) :
    (∫ d in entryBand s m y ξ, bandDensity k θ (entryTime x y u) (leftSpan s m x y u ξ) d) =
      ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q := by
  rw [integral_entryBand hm hy, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ico fun q hq => ?_
  have hd := add_pos_of_pos_of_nonneg (rightBase_pos hm hx hxy hξ) hq.1
  have hl := leftSpan_pos hm hxy hξ u
  have ht := entryTime_pos hxy.ne' u
  rw [bandDensity, entryDensity, entryMass_right m hy hxy hu ξ,
    log_mul (add_pos hd hl).ne' (rpow_pos_of_pos ht θ).ne', log_rpow ht,
    neg_add, ← sub_eq_add_neg]

include hm hx hu hξ in
theorem sum_integral_bandDensity_le (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ z, 0 ≤ k z)
    (hone : ∫ t, k t = 1) (hθ : 0 < θ) :
    (∑ y ∈ rightEntries s x u T,
      ∫ d in entryBand s m y ξ, bandDensity k θ (entryTime x y u) (leftSpan s m x y u ξ) d)
      ≤ 1 := by
  refine le_trans ?_ ((le_add_of_nonneg_left ?_).trans_eq
    (interior_add_entries_top hm hx hk hs hone hθ u hu))
  · calc
      _ = ∑ y ∈ rightEntries s x u T, ∫ q in Set.Ioc 0 (m y), entryDensity s m k θ x y u q := by
        refine sum_congr rfl fun y hy => ?_
        obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
        exact integral_bandDensity hm hx hy hxy hu hξ k θ
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y hy _ => ?_)
        · obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hy, hxy.ne'⟩
        · exact setIntegral_nonneg measurableSet_Ioc fun q hq =>
            div_nonneg (hp _) (entryMass_pos hm hx (mem_filter.mp hy).2 u hq.1.le).le
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (hp _) (div_nonneg hθ.le (le_of_lt ht))

include hm hx hu hξ in
theorem sum_integral_norm_entryKernel_le (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ z, 0 ≤ k z)
    (hone : ∫ t, k t = 1) (hθ : 0 < θ) (Y : Bias → ℝ → ℝ → E)
    (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1) :
    (∑ y ∈ rightEntries s x u T, ∫ d in entryBand s m y ξ,
      ‖entryKernel k θ (entryTime x y u) (leftSpan s m x y u ξ) (Y u x y) d‖ / d)
      ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (sum_integral_bandDensity_le hm hx hu hξ T hk hs hp hone hθ)
  intro y hy
  obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
  have hr := rightBase_pos hm hx hxy hξ
  have hl := leftSpan_pos hm hxy hξ u
  have hg := continuousOn_entryKernel (R := rightBase s m y ξ + m y) hk θ
    (entryTime x y u) (Y u x y) hr hl
  refine setIntegral_mono_on
    ((hg.norm.div continuousOn_id (fun _ hd => (hr.trans_le hd.1).ne')).integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self) (integrable_bandDensity hk θ _ hr hl) measurableSet_Ico ?_
  intro d hd
  have hd' := hr.trans_le hd.1
  rw [entryKernel, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (hp _) (div_nonneg hd'.le (add_pos hd' hl).le)), bandDensity,
    div_le_iff₀ hd']
  refine (mul_le_of_le_one_right
    (mul_nonneg (hp _) (div_nonneg hd'.le (add_pos hd' hl).le)) (hY y hy hxy)).trans_eq ?_
  ring

variable [CompleteSpace E]

/-- After cancellation of `d` against `dd/d`, this is the square-function
integrand for the second endpoint term. -/
@[expose] noncomputable def edgeOscillation (f : ℝ → E) (ξ ℓ d : ℝ) : ℝ :=
  ℓ ^ 2 / (d + ℓ) ^ 3 * ‖avgPlus f ξ d - avgMinus f ξ ℓ‖ ^ 2

theorem integrable_edgeOscillation (Z : ℝ → E) (hr : 0 < rightBase s m y ξ) (hl : 0 < ℓ) :
    IntegrableOn (edgeOscillation (massStep s m Z) ξ ℓ) (entryBand s m y ξ) := by
  let I := Set.Icc (rightBase s m y ξ) (rightBase s m y ξ + m y)
  have hc : ContinuousOn (fun d => d + ℓ) I := continuousOn_id.add continuousOn_const
  have hn : ∀ d ∈ I, (d + ℓ) ^ 3 ≠ 0 :=
    fun _ hd => pow_ne_zero _ (add_pos (hr.trans_le hd.1) hl).ne'
  have hi := integrable_massStep s m Z
  have hp := intervalIntegral.continuous_primitive (fun _ _ => hi.intervalIntegrable) ξ
  have ha : ContinuousOn (avgPlus (massStep s m Z) ξ) I :=
    ((continuousOn_id (s := I)).inv₀ (fun d hd => (hr.trans_le hd.1).ne')).smul
      (hp.comp (continuous_const.add continuous_id)).continuousOn
  have h : ContinuousOn (edgeOscillation (massStep s m Z) ξ ℓ) I :=
    (continuousOn_const.div (hc.pow 3) hn).mul ((ha.sub continuousOn_const).norm.pow 2)
  exact h.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private theorem weighted_square (A B K M D : ℝ) (hd : 0 < d) (hl : 0 < ℓ)
    (hp : 0 ≤ K) (hK : K ≤ M) (hB : B ^ 2 ≤ D ^ 2) :
    2 * A * (ℓ / (d + ℓ) * (K * (d / (d + ℓ)) * B) / d) ≤
      A ^ 2 * (K / (d + ℓ)) + M * (ℓ ^ 2 / (d + ℓ) ^ 3 * D ^ 2) := by
  have hσ := add_pos hd hl
  have h : 0 ≤ K / (d + ℓ) * (A - ℓ / (d + ℓ) * B) ^ 2 :=
    mul_nonneg (div_nonneg hp hσ.le) (sq_nonneg _)
  have h' : K * (ℓ ^ 2 / (d + ℓ) ^ 3 * B ^ 2) ≤ M * (ℓ ^ 2 / (d + ℓ) ^ 3 * D ^ 2) :=
    mul_le_mul hK
      (mul_le_mul_of_nonneg_left hB (div_nonneg (sq_nonneg _) (pow_nonneg hσ.le _)))
      (mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hσ.le _)) (sq_nonneg _)) (hp.trans hK)
  refine le_trans ?_ (add_le_add_right h' _)
  rw [← sub_nonneg]
  convert h using 1
  field_simp
  ring

theorem edgePartTwo_weighted (A : ℝ) (f : ℝ → E) (ξ θ t : ℝ) {v : E} (hv : ‖v‖ ≤ 1)
    (hp : ∀ z, 0 ≤ k z) (hK : ∀ z, k z ≤ C / J) (hd : 0 < d) (hl : 0 < ℓ) :
    2 * A * edgePartTwo f ξ ℓ (entryKernel k θ t ℓ v) d ≤
      A ^ 2 * bandDensity k θ t ℓ d + C / J * edgeOscillation f ξ ℓ d := by
  rw [edgePartTwo, entryKernel, real_inner_smul_left, bandDensity, edgeOscillation]
  refine weighted_square _ _ _ _ _ hd hl (hp _) (hK _) ?_
  rw [sq_le_sq]
  exact ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv)).trans
    (le_abs_self _)

include hm hx hy hxy hξ in
private theorem integral_edgePartTwo_weighted (A : ℝ) (θ : ℝ) (u : Bias) (Z : ℝ → E)
    {v : E} (hv : ‖v‖ ≤ 1) (hk : Continuous k) (hp : ∀ z, 0 ≤ k z)
    (hK : ∀ z, k z ≤ C / J) :
    let ℓ := leftSpan s m x y u ξ
    let t := entryTime x y u
    let f := massStep s m Z
    2 * A * (∫ d in entryBand s m y ξ, edgePartTwo f ξ ℓ (entryKernel k θ t ℓ v) d) ≤
      A ^ 2 * (∫ d in entryBand s m y ξ, bandDensity k θ t ℓ d) +
      C / J * (∫ d in entryBand s m y ξ, edgeOscillation f ξ ℓ d) := by
  have hr := rightBase_pos hm hx hxy hξ
  have hl := leftSpan_pos hm hxy hξ u
  have hi := (integrable_edgeParts hm hx hy hxy hξ hk θ u v Z).2
  have hj := integrable_bandDensity hk θ (entryTime x y u) hr hl
  have hw := integrable_edgeOscillation Z hr hl
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hj.const_mul _) (hw.const_mul _)]
  exact setIntegral_mono_on (hi.const_mul _) ((hj.const_mul _).add (hw.const_mul _))
    measurableSet_Ico fun d hd =>
      edgePartTwo_weighted A _ _ _ _ hv hp hK (hr.trans_le hd.1) hl

include hm hx hu hξ in
/-- Cauchy's inequality for the complete second right-entry contribution
of `B_Y`. The bound has the manuscript's factor `C₀/J` before the sum of
weighted oscillations, uniformly for finite and infinite cutoffs. -/
theorem sum_edgePartTwo_sq_le (T : WithTop ℝ) (hk : Continuous k)
    (hs : Function.support k ⊆ Set.Icc (L - J) (L + J)) (hp : ∀ z, 0 ≤ k z)
    (hone : ∫ t, k t = 1) (hθ : 0 < θ) (hK : ∀ z, k z ≤ C / J)
    (Y : Bias → ℝ → ℝ → E) (hY : ∀ y ∈ s, x < y → ‖Y u x y‖ ≤ 1) (Z : ℝ → E) :
    let f := massStep s m Z
    let ℓ := fun y => leftSpan s m x y u ξ
    let g := fun y => entryKernel k θ (entryTime x y u) (ℓ y) (Y u x y)
    (∑ y ∈ rightEntries s x u T,
      ∫ d in entryBand s m y ξ, edgePartTwo f ξ (ℓ y) (g y) d) ^ 2 ≤
      C / J * ∑ y ∈ rightEntries s x u T,
        ∫ d in entryBand s m y ξ, edgeOscillation f ξ (ℓ y) d := by
  intro f ℓ g
  let A := ∑ y ∈ rightEntries s x u T,
    ∫ d in entryBand s m y ξ, edgePartTwo f ξ (ℓ y) (g y) d
  let B := ∑ y ∈ rightEntries s x u T, ∫ d in entryBand s m y ξ,
    bandDensity k θ (entryTime x y u) (ℓ y) d
  let W := ∑ y ∈ rightEntries s x u T,
    ∫ d in entryBand s m y ξ, edgeOscillation f ξ (ℓ y) d
  have hB : B ≤ 1 := sum_integral_bandDensity_le hm hx hu hξ T hk hs hp hone hθ
  have h : 2 * A * A ≤ A ^ 2 * B + C / J * W := by
    conv_lhs => rhs; unfold A
    unfold B W
    conv_lhs => rw [mul_sum]
    conv_rhs => rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    obtain ⟨hy, hxy, _⟩ := mem_filter.mp hy
    exact integral_edgePartTwo_weighted hm hx hy hxy hξ A θ u Z (hY y hy hxy) hk hp hK
  change A ^ 2 ≤ C / J * W
  linarith only [h, mul_le_of_le_one_right (sq_nonneg A) hB]

end RemovableSingularityLean.OrderedLine
