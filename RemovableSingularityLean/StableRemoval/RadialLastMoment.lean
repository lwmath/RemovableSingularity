/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCutCost
public import RemovableSingularityLean.Weights.BandMomentDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The inverse moment after the last cutoff

§7. Both the interior and the thin strip are controlled
by the interpolated moment. On the ends its replacement by the fourth
inverse power still dominates the desired power.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
open Real

private theorem radial_last_powers {φ : ℝ → ℝ} {M t d w η : ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : η ∈ Ioc (0:ℝ) 1)
    (ht : 0 ≤ t*M) (hd : 0 < d) (hd' : d ≤ 1) (hw : 0 ≤ w) :
    w*d^(-(2+η/2)) ≤ w*d^(-4:ℝ) ∧
    w*d^(-(2+η/2)) ≤ w*d^(-2:ℝ) * bandPsi φ η (bandCutoff (t*M)/1000) d := by
  have hp : 0 < bandCutoff (t*M)/1000 := div_pos (exp_pos _) (by norm_num)
  have hp' : bandCutoff (t*M)/1000 ≤ 1 := by
    have hu : bandCutoff (t*M) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht)
    linarith only [hu]
  refine ⟨mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hd hd' (by linarith only [hη.2])) hw,?_⟩
  rw [neg_add,Real.rpow_add hd,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (band_psi_bounds hc hmon hl hr hη.1 hp hd hd' hp').1
      (rpow_pos_of_pos hd _).le) hw

theorem radial_last_moment {S : Set E3} {M : ℝ} {j : ℕ} {δ : ℕ → ℝ} {W χ : E3 → ℝ}
    {K τ η : ℝ} {φ : ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : η ∈ Ioc (0:ℝ) 1)
    (hδ : 0 ≤ δ (j+1)*M) (hM : 400*j+400 ≤ M)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (ha : IntegrableOn (fun x => χ x^2 * W x) S μ)
    (hb : ∀ x ∈ S, χ x ∈ Icc (0:ℝ) 1)
    (hz : ∀ x ∈ S, x ∉ countCore S M δ j → χ =ᶠ[𝓝[S] x] fun _ => 0) :
    let V := countCore S M δ j
    let d := relativeCurvatureRadius S
    let E := {x ∈ V | M/4 ≤ |logRadius x-M|}
    let T := {x ∈ V | d x ≤ 2*bandCutoff (δ j*M)}
    let I := countInterior S M δ j
    let D := bandMomentDensity S W φ η M δ j
    let q := fun x => d x^(-(2+η/2))
    let u := fun x => χ x^2 * W x * q x
    IntegrableOn D I μ → (∫ x in I, D x ∂μ) ≤ K →
    IntegrableOn (fun x => W x * d x^(-4:ℝ)) E μ → (∫ x in E, W x * d x^(-4:ℝ) ∂μ) ≤ τ →
    IntegrableOn D T μ → (∫ x in T, D x ∂μ) ≤ τ →
    (∀ x ∈ S, 0 ≤ q x) ∧ IntegrableOn u S μ ∧ (∫ x in S, u x ∂μ) ≤ K+τ+τ := by
  intro V d E T I D q u hiI hI hiE hE hiT hT
  let R := fun x => W x * d x^(-4:ℝ)
  let a := I.indicator D
  let b := E.indicator R
  let c := T.indicator D
  let g := a+b+c
  have hS := measurableSet_gap_surface hs
  have hmeI := band_interior_measurable hs hp M δ j
  obtain ⟨hmeE,hmeT⟩ := radial_cut_regions (M := M) (j := j) (δ := δ) hs hp
  have hia : Integrable a μ := hiI.integrable_indicator hmeI
  have hib : Integrable b μ := hiE.integrable_indicator hmeE
  have hic : Integrable c μ := hiT.integrable_indicator hmeT
  have hig : Integrable g μ := (hia.add hib).add hic
  have hd (x) (hx : x ∈ S) : 0 < d x := by
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr (hp.1 hx).2
    exact div_pos (cappedRadius_pos hs (by positivity) hx) hx'
  have hq (x) (hx : x ∈ S) : 0 ≤ q x := (rpow_pos_of_pos (hd x hx) _).le
  have hsub := count_core_subset S M δ j
  have hD (x) (hx : x ∈ countDomain S M δ j) : 0 ≤ D x :=
    mul_nonneg (mul_nonneg (hw x hx).le (rpow_pos_of_pos (hd x hx.1.1) _).le) (exp_pos _).le
  have ha₀ (x) : 0 ≤ a x := indicator_nonneg
    (fun y hy => hD y (band_interior_subset hs hp hy)) x
  have hb₀ (x) : 0 ≤ b x := indicator_nonneg (s := E) (f := R)
    (fun y hy => mul_nonneg (hw y (hsub hy.1)).le (rpow_pos_of_pos (hd y hy.1.1.1) _).le) x
  have hc₀ (x) : 0 ≤ c x := indicator_nonneg (s := T) (f := D) (fun y hy => hD y (hsub hy.1)) x
  have hg (x) : 0 ≤ g x := add_nonneg (add_nonneg (ha₀ x) (hb₀ x)) (hc₀ x)
  have hu (x) (hx : x ∈ S) : 0 ≤ u x ∧ u x ≤ g x := by
    by_cases h : x ∈ V
    · have hnorm : 0 < ‖x‖ := h.1.2.1
      have hd' : d x ≤ 1 := (div_le_one hnorm).mpr
        ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖/100) S x).trans
          (by linarith only [hnorm]))
      have hw' := (hw x (hsub h)).le
      obtain ⟨h₁,h₂⟩ := radial_last_powers hc hmon hl hr hη hδ (hd x hx) hd' hw'
      have h₀ : u x ≤ W x*q x := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hw' (pow_le_one₀ (hb x hx).1 (hb x hx).2)) (hq x hx)
      refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hw') (hq x hx),h₀.trans ?_⟩
      change W x*q x ≤ a x+b x+c x
      by_cases he : M/4 ≤ |logRadius x-M|
      · have hb' : b x = R x := indicator_of_mem (show x ∈ E from ⟨h,he⟩) _
        apply h₁.trans
        rw [← show R x = W x * d x ^ (-4:ℝ) from rfl,← hb']
        exact (le_add_of_nonneg_left (ha₀ x)).trans (le_add_of_nonneg_right (hc₀ x))
      change W x*q x ≤ D x at h₂
      refine h₂.trans ?_
      by_cases ht : d x ≤ 2*bandCutoff (δ j*M)
      · have hc' : c x = D x := indicator_of_mem (show x ∈ T from ⟨h,ht⟩) _
        rw [← hc']
        exact le_add_of_nonneg_left (add_nonneg (ha₀ x) (hb₀ x))
      obtain ⟨hl',hu'⟩ := abs_lt.mp (lt_of_not_ge he)
      have hi : x ∈ I := ⟨⟨hx,hnorm,by linarith only [hM,hl'],by linarith only [hM,hu']⟩,
        Or.inr (lt_of_not_ge ht)⟩
      have ha' : a x = D x := indicator_of_mem hi _
      rw [← ha']
      exact (le_add_of_nonneg_right (hb₀ x)).trans (le_add_of_nonneg_right (hc₀ x))
    have hu' : u x = 0 := by simp [u,(hz x hx h).self_of_nhdsWithin hx]
    exact ⟨hu'.ge,hu'.le.trans (hg x)⟩
  have hqc : ContinuousOn q S :=
    (initial_radius_continuous hs hp).rpow_const fun x hx => Or.inl (hd x hx).ne'
  have hiu : IntegrableOn u S μ := by
    refine hig.integrableOn.mono' (ha.aestronglyMeasurable.mul
      (hqc.aestronglyMeasurable hS)) ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_of_nonneg (hu x hx).1]
    exact (hu x hx).2
  refine ⟨hq,hiu,(setIntegral_mono_on hiu hig.integrableOn hS (fun x hx => (hu x hx).2)).trans
    ((integral_mono_measure Measure.restrict_le_self (ae_of_all _ hg) hig).trans ?_)⟩
  unfold g
  rw [integral_add' (hia.add hib) hic,integral_add' hia hib]
  unfold a b c
  rw [integral_indicator hmeI,integral_indicator hmeE,integral_indicator hmeT]
  exact add_le_add (add_le_add hI hE) hT

end RemovableSingularityLean.StableRemoval
