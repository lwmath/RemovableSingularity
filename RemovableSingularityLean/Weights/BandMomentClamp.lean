/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signed exchange by symmetric truncation

§7. The pointwise estimate concerns the sum of both
traces, while the angular integral counts each label separately.
Offset the clamped values by a common nonnegative density before
exchange. The offset cancels, preserving the factor of two.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter MeasureTheory Topology
open scoped ENNReal

local notation "E" => ENNReal.ofReal

theorem band_moment_clamp_pair {u v w B : ℝ} (hb : 0 ≤ B) (hw : 0 ≤ w)
    (h : u + v ≤ 2*w) :
    B + max (-B) (min B u) ≤ B - max (-B) (min B v) + 2*w := by
  rcases max_choice (-B) (min B u) with h₁|h₁ <;>
    rcases max_choice (-B) (min B v) with h₂|h₂ <;>
    rw [h₁,h₂] <;> linarith only [hb,hw,h,min_le_left B u,min_le_left B v,
      min_le_right B u,min_le_right B v]

private theorem band_moment_clamp_bound {u B : ℝ} (hb : 0 ≤ B) :
    -B ≤ max (-B) (min B u) ∧ max (-B) (min B u) ≤ B ∧
      |max (-B) (min B u)| ≤ |u| := by
  refine ⟨le_max_left _ _,max_le (by linarith only [hb]) (min_le_left _ _),abs_le.mpr ⟨?_,?_⟩⟩
  · exact le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hb) (neg_abs_le _))
  exact max_le ((neg_nonpos.mpr hb).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self u))

private theorem band_moment_clamp_limit {μ : Measure ℝ} {g b : ℝ → ℝ}
    (hg : Integrable g μ) (hb : Integrable b μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ b x ∧ (b x = 0 → g x = 0)) :
    Tendsto (fun n : ℕ => ∫ x, max (-(n*b x)) (min (n*b x) (g x)) ∂μ)
      atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) ?_ hg.norm ?_ ?_
  · intro n
    have hu := hb.const_mul (n:ℝ)
    exact (hu.neg.sup (hu.inf hg)).1
  · intro n
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (band_moment_clamp_bound (u := g x) (mul_nonneg (Nat.cast_nonneg _) hx.1)).2.2
  filter_upwards [h] with x hx
  refine tendsto_const_nhds.congr' ?_
  rcases hx.1.eq_or_lt with he|hp
  · exact Eventually.of_forall fun _ => by simp [hx.2 he.symm,he.symm]
  obtain ⟨N,hN⟩ := exists_nat_gt (|g x| / b x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he := abs_le.mp ((div_le_iff₀ hp).mp (hN.le.trans (Nat.cast_le.mpr hn)))
  rw [min_eq_right he.2,max_eq_right he.1]

theorem band_moment_clamp_sum {ι : Type} [Fintype ι] {μ : Measure ℝ} {J : ℝ≥0∞}
    {b g : ι → ℝ → ℝ} (hg : ∀ i, Integrable (g i) μ) (hb : ∀ i, Integrable (b i) μ)
    (h : ∀ i, ∀ᵐ x ∂μ, 0 ≤ b i x ∧ (b i x = 0 → g i x = 0))
    (hbound : ∀ n : ℕ, let B := fun i x => n*b i x
      let c := fun i x => max (-(B i x)) (min (B i x) (g i x))
      (∑' i, ∫⁻ x, E (B i x + c i x) ∂μ) ≤
        (∑' i, ∫⁻ x, E (B i x - c i x) ∂μ) + E 2 * J) :
    E (∑' i, ∫ x, g i x ∂μ) ≤ J := by
  by_cases hJ : J = ⊤
  · rw [hJ]
    exact le_top
  rw [tsum_fintype,ENNReal.ofReal_le_iff_le_toReal hJ]
  have hlim := tendsto_finsetSum (f := fun i (n : ℕ) => ∫ x, max (-(n*b i x)) (min (n*b i x) (g i x)) ∂μ)
    (a := fun i => ∫ x, g i x ∂μ) Finset.univ
    (fun i _ => band_moment_clamp_limit (hg i) (hb i) (h i))
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  let B := fun i x => n*b i x
  let c := fun i x => max (-(B i x)) (min (B i x) (g i x))
  have hi (i) : Integrable (B i) μ := (hb i).const_mul _
  have hj (i) : Integrable (c i) μ := (hi i).neg.sup ((hi i).inf (hg i))
  have hp (i) : ∀ᵐ x ∂μ, -B i x ≤ c i x ∧ c i x ≤ B i x := by
    filter_upwards [h i] with x hx
    have hv := band_moment_clamp_bound (u := g i x) (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hx.1)
    exact ⟨hv.1,hv.2.1⟩
  have he (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i) μ) (hn : ∀ i, 0 ≤ᵐ[μ] f i) :
      (∑' i, ∫⁻ x, E (f i x) ∂μ) = E (∑ i, ∫ x, f i x ∂μ) := by
    rw [tsum_fintype,ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg_of_ae (hn i))]
    exact Finset.sum_congr rfl fun i _ => (ofReal_integral_eq_lintegral_ofReal (hf i) (hn i)).symm
  have h₁ (i) : 0 ≤ᵐ[μ] (fun x => B i x + c i x) :=
    (hp i).mono fun x hv => by change 0 ≤ B i x + c i x; linarith only [hv.1]
  have h₂ (i) : 0 ≤ᵐ[μ] (fun x => B i x - c i x) :=
    (hp i).mono fun _ hv => sub_nonneg.mpr hv.2
  have h₀ := hbound n
  change (∑' i, ∫⁻ x, E (B i x + c i x) ∂μ) ≤
    (∑' i, ∫⁻ x, E (B i x - c i x) ∂μ) + E 2 * J at h₀
  rw [he (fun i x => B i x + c i x) (fun i => (hi i).add (hj i)) h₁,
    he (fun i x => B i x - c i x) (fun i => (hi i).sub (hj i)) h₂] at h₀
  have H := (ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hJ)).ne⟩)).mp h₀
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hJ)).ne,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => integral_nonneg_of_ae (h₂ i)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] at H
  simp_rw [integral_add (hi _) (hj _),integral_sub (hi _) (hj _)] at H
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at H
  change (∑ i, ∫ x, c i x ∂μ) ≤ J.toReal
  linarith only [H]

end RemovableSingularityLean.Weights
