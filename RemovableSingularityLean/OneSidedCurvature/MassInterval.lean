/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassJacobi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An interval carrying curvature on each polar ray

§4. For modest values of the area density, use the core at
the curvature scale. For a large density, use the last crossing before
the maximum derivative. The same integral estimates suffice in both cases.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory

variable {K j d κ : ℝ → ℝ} {C T R c Q : ℝ}

private theorem mass_area {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hj : ContinuousOn j (Icc a b)) (h : ∀ u ∈ Icc a b, j u ≤ L * u) :
    (∫ u in Ioc a b, j u) ≤ L * b ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le hab]
  refine (intervalIntegral.integral_mono_on hab (hj.intervalIntegrable_of_Icc hab)
    (g := fun u => L * u) (by exact (continuous_const.mul continuous_id).intervalIntegrable _ _)
    h).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_id]
  nlinarith only [mul_nonneg hL (sq_nonneg a)]

theorem mass_interval
    (hj : j 0 = 0) (hd : d 0 = 1)
    (hj' : ∀ u ∈ Icc 0 R, HasDerivAt j (d u) u)
    (hd' : ∀ u ∈ Icc 0 R, HasDerivAt d (-K u * j u) u)
    (hk : ContinuousOn K (Icc 0 R)) (hκ : ContinuousOn κ (Icc 0 R))
    (hC : 0 ≤ C) (hK : ∀ u ∈ Icc 0 R, K u ≤ C)
    (hgauss : ∀ u ∈ Icc 0 R, -K u ≤ κ u ^ 2)
    (hsmall : C * R ^ 2 ≤ 1 / 8) (hT : R ≤ T)
    (hc : 0 < c) (hc' : c ≤ 1) (hq : 0 < Q) (hqt : 1 ≤ Q * T) (hcore : c / Q ≤ R)
    (hbase : ∀ u ∈ Icc 0 (c / Q), Q / 2 ≤ κ u ∧ j u ≤ 2 * u)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    ∃ L a b : ℝ, 0 < L ∧ 0 ≤ a ∧ a < b ∧ b ≤ R ∧ a ≤ r ∧
      c ^ 2 * j r ≤ 32 * L * T ∧
      (∀ u ∈ Icc a (max b r), L / 8 * (u - a) ≤ j u) ∧
      (∫ u in Ioc a b, j u) ≤ L * (4 * T) ^ 2 ∧
      L / 2 ≤ ∫ u in Ioc a b, κ u ^ 2 * j u := by
  have ht := hr.1.trans_le (hr.2.trans hT)
  have hc₂ : c ^ 2 ≤ 1 := by nlinarith
  have hcj : ContinuousOn j (Icc 0 R) := fun u hu => (hj' u hu).continuousAt.continuousWithinAt
  have hlow := mass_jacobi_lower hj hd hj' hd' hC hK hsmall
  have hpos (u) (hu : u ∈ Icc 0 R) : 0 ≤ j u :=
    (div_nonneg hu.1 zero_le_two).trans (hlow u hu)
  by_cases h : j r ≤ 4 * r
  · have hb := div_pos hc hq
    have hsub : Icc (0 : ℝ) (c / Q) ⊆ Icc 0 R := Icc_subset_Icc_right hcore
    refine ⟨c ^ 2 / 8,0,c / Q,by positivity,le_rfl,hb,hcore,hr.1.le,?_,?_,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left (h.trans
        (mul_le_mul_of_nonneg_left (hr.2.trans hT) (by norm_num))) (sq_nonneg c)]
    · intro u hu
      have hu' := Icc_subset_Icc_right (max_le hcore hr.2) hu
      exact le_trans (by nlinarith only [hu.1, mul_le_mul_of_nonneg_right hc₂ hu.1]) (hlow u hu')
    · have harea := mass_area hb.le (by norm_num : (0 : ℝ) ≤ 2) (hcj.mono hsub)
        (fun u hu => (hbase u hu).2)
      have hdv : c / Q ≤ c * T := (div_le_iff₀ hq).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hqt hc.le])
      nlinarith only [harea, (sq_le_sq₀ hb.le (by positivity : 0 ≤ c * T)).mpr hdv,
        sq_nonneg (c * T)]
    · rw [← intervalIntegral.integral_of_le hb.le]
      have hcont := ((hκ.pow 2).mul hcj).mono hsub
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hb.le
        (f := fun u => (Q ^ 2 / 8) * u)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        (hcont.intervalIntegrable_of_Icc hb.le) (by
          intro u hu
          have hh := (sq_le_sq₀ (half_pos hq).le ((half_pos hq).le.trans
            (hbase u hu).1)).mpr (hbase u hu).1
          have hmul := mul_le_mul hh (hlow u (hsub hu)) (div_nonneg hu.1 zero_le_two) (sq_nonneg _)
          change Q ^ 2 / 8 * u ≤ κ u ^ 2 * j u
          linarith only [hmul])
      refine le_trans (le_of_eq ?_) hmono
      rw [intervalIntegral.integral_const_mul,integral_id]
      field_simp
      ring
  obtain ⟨L,a,b,hL,ha,hab,hbr,hdb,hda,hjL,hder⟩ :=
    mass_jacobi_crossing hj hd hj' hd' hC hK hsmall hr (lt_of_not_ge h)
  have hl : 0 < L := by linarith
  have hb := ha.trans hab
  have hrT := hr.2.trans hT
  have hbR := hbr.trans hr.2
  have hs := Icc_subset_Icc ha.le hbR
  refine ⟨L,a,b,hl,ha.le,hab,hbR,hab.le.trans hbr,?_,?_,?_,?_⟩
  · calc
      _ ≤ j r := mul_le_of_le_one_left (hpos _ ⟨hr.1.le,hr.2⟩) hc₂
      _ ≤ L * T := (hjL r ⟨hr.1.le,le_rfl⟩).trans (mul_le_mul_of_nonneg_left hrT hl.le)
      _ ≤ _ := by nlinarith only [mul_pos hl ht]
  · rw [max_eq_right hbr]
    intro u hu
    linarith only [(hder u hu).2]
  · have harea := mass_area hab.le hl.le (hcj.mono hs)
      (fun u hu => hjL u (Icc_subset_Icc ha.le hbr hu))
    nlinarith only [harea,mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hb.le ht.le).mpr (hbr.trans hrT)) hl.le, mul_nonneg hl.le (sq_nonneg T)]
  rw [← intervalIntegral.integral_of_le hab.le]
  have hi : IntervalIntegrable (fun u => -K u * j u) volume a b :=
    ((hk.neg.mul hcj).mono hs).intervalIntegrable_of_Icc hab.le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := d)
    (fun u hu => hd' u (hs (by rwa [uIcc_of_le hab.le] at hu))) hi
  refine le_trans (b := ∫ u in a..b, -K u * j u) (by rw [he,hdb,hda]; linarith)
    (intervalIntegral.integral_mono_on hab.le hi
      (((hκ.pow 2).mul hcj).mono hs |>.intervalIntegrable_of_Icc hab.le) ?_)
  exact fun u hu => mul_le_mul_of_nonneg_right (hgauss u (hs hu)) (hpos u (hs hu))

end RemovableSingularityLean.OneSidedCurvature
