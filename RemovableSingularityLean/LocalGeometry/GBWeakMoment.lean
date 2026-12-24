/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import RemovableSingularityLean.LocalGeometry.GBWeakCompact

/-!
# Moment control under weak convergence

§2. On a finite measure space an integer moment bound of order
at least two gives both a bounded family in L² and a convex closed
constraint in that Hilbert space. Keep the higher exponent in the
limit by using strong L² convergence in measure for the closure step.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem convex_moment_ball {p : ℝ≥0∞} (hp : 1 ≤ p) (B : ℝ≥0∞) :
    Convex ℝ {f : Lp ℝ 2 μ | eLpNorm f p μ ≤ B} := by
  intro f hf g hg a b ha hb hab
  change eLpNorm (a • f + b • g : Lp ℝ 2 μ) p μ ≤ B
  have he := (Lp.coeFn_add (a • f) (b • g)).trans
    ((Lp.coeFn_smul a f).add (Lp.coeFn_smul b g))
  rw [eLpNorm_congr_ae he]
  apply (eLpNorm_add_le hp).trans
  rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg ha,
    Real.eNorm_of_nonneg hb]
  calc
    _ ≤ ENNReal.ofReal a * B + ENNReal.ofReal b * B :=
      add_le_add (mul_le_mul_right hf _) (mul_le_mul_right hg _)
    _ = B := by rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

private theorem isClosed_moment_ball (p B : ℝ≥0∞) :
    IsClosed {f : Lp ℝ 2 μ | eLpNorm f p μ ≤ B} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u v hu huv
  exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hu)
    (tendstoInMeasure_of_tendsto_Lp huv) (fun i => Lp.aestronglyMeasurable (u i))

private theorem isBounded_moment_ball [IsFiniteMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {B : ℝ≥0∞} (hB : B ≠ ∞) :
    Bornology.IsBounded {f : Lp ℝ 2 μ | eLpNorm f n μ ≤ B} := by
  let d : ℝ := 1 / (2 : ℝ≥0∞).toReal - 1 / (n : ℝ≥0∞).toReal
  have hd : 0 ≤ d := by
    refine sub_nonneg.mpr (one_div_le_one_div_of_le ?_ ?_)
    · exact ENNReal.toReal_pos (by norm_num) (by norm_num)
    · exact ENNReal.toReal_mono (by simp) (by exact_mod_cast hn)
  have hc : B * μ univ ^ d ≠ ∞ := ENNReal.mul_ne_top hB
    (ENNReal.rpow_ne_top_of_nonneg hd (measure_ne_top μ _))
  apply (isBounded_closedBall (x := (0 : Lp ℝ 2 μ)) (r := (B * μ univ ^ d).toReal)).subset
  intro f hf
  rw [mem_closedBall_zero_iff, Lp.norm_def]
  exact ENNReal.toReal_mono hc ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (2 : ℝ≥0∞) ≤ n by exact_mod_cast hn) (Lp.aestronglyMeasurable f)).trans
      (mul_le_mul_left hf _))

private theorem moment_ball_of_integral {n : ℕ} (hn : 2 ≤ n)
    {f : X → ℝ} (hf : MemLp f n μ) {M : ℝ} (hm : (∫ x, |f x| ^ n ∂μ) ≤ M) :
    eLpNorm f n μ ≤ ENNReal.ofReal (M ^ (n : ℝ)⁻¹) := by
  have h0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← ofReal_lpNorm hf, lpNorm_eq_integral_norm_rpow_toReal h0 (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  simp_rw [Real.norm_eq_abs, Real.rpow_natCast]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (by positivity) hm (by positivity)

private theorem lp_bound_of_moment [IsFiniteMeasure μ] {n : ℕ} {f : X → ℝ}
    {M p : ℝ} (hM : 0 ≤ M) (hp : 1 < p) (hpn : p ≤ n)
    (hm : eLpNorm f n μ ≤ ENNReal.ofReal (M ^ (n : ℝ)⁻¹)) :
    MemLp f (ENNReal.ofReal p) μ ∧ lpNorm f (ENNReal.ofReal p) μ ≤
      M ^ (n : ℝ)⁻¹ * μ.real univ ^ (1 / p - 1 / (n : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpn' : ENNReal.ofReal p ≤ n :=
    (ENNReal.ofReal_le_ofReal hpn).trans_eq (ENNReal.ofReal_natCast n)
  have hn : MemLp f n μ := memLp_iff.mpr (hm.trans_lt ENNReal.ofReal_lt_top)
  have hd : 0 ≤ 1 / p - 1 / (n : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpn)
  refine ⟨hn.mono_exponent hpn', ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpn' hn.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_natCast] at h
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hd (measure_ne_top μ _))) (h.trans (mul_le_mul_left hm _))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
    toReal_eLpNorm] at hb

private theorem toLp_test_inner (u : Lp ℝ 2 μ) {φ : X → ℝ} (hφ : MemLp φ 2 μ) :
    ⟪hφ.toLp φ, u⟫ = ∫ x, u x * φ x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, mul_comm]

/-- A moment bound yields an Lᵖ representative of all limits against
L² tests, with the finite-measure factor explicit. -/
theorem exists_lp_limit_of_moment [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ℕ} {M p : ℝ} (hp : 1 < p) (hn : 2 ≤ n) (hpn : p ≤ n)
    (f : ι → X → ℝ) (hf : ∀ i, MemLp (f i) n μ)
    (hM : ∀ᶠ i in l, (∫ x, |f i x| ^ n ∂μ) ≤ M) :
    ∃ g : X → ℝ, MemLp g (ENNReal.ofReal p) μ ∧
      lpNorm g (ENNReal.ofReal p) μ ≤ M ^ (n : ℝ)⁻¹ * μ.real univ ^ (1 / p - 1 / (n : ℝ)) ∧
      ∀ φ : X → ℝ, MemLp φ 2 μ → ∀ b : ℝ,
        Tendsto (fun i => ∫ x, f i x * φ x ∂μ) l (𝓝 b) → (∫ x, g x * φ x ∂μ) = b := by
  let B := ENNReal.ofReal (M ^ (n : ℝ)⁻¹)
  have hn' : (2 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  let u := fun i => ((hf i).mono_exponent hn').toLp (f i)
  have hu (i : ι) : u i =ᵐ[μ] f i := ((hf i).mono_exponent hn').coeFn_toLp
  have hb : ∀ᶠ i in l, eLpNorm (u i) n μ ≤ B := by
    filter_upwards [hM] with i hi
    rw [eLpNorm_congr_ae (hu i)]
    exact moment_ball_of_integral hn (hf i) hi
  obtain ⟨v, hv, hl⟩ := exists_inner_limit_of_convex
    (convex_moment_ball ((show (1 : ℝ≥0∞) ≤ 2 by norm_num).trans hn') B)
    (isClosed_moment_ball _ _) (isBounded_moment_ball hn ENNReal.ofReal_ne_top) u hb
  obtain ⟨i, hi⟩ := hM.exists
  have hM0 : 0 ≤ M := (integral_nonneg (fun _ => by positivity)).trans hi
  have hv' := lp_bound_of_moment (f := v) (μ := μ) hM0 hp hpn hv
  refine ⟨v, hv'.1, hv'.2, fun φ hφ b ht => ?_⟩
  rw [← toLp_test_inner v hφ]
  apply hl
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [toLp_test_inner (u j) hφ]
  apply integral_congr_ae
  filter_upwards [hu j] with x hx
  rw [hx]

end RemovableSingularityLean.LocalGeometry
