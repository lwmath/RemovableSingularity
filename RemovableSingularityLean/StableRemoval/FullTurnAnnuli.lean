/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnWindow
import RemovableSingularityLean.Weights.InitialOverlap
import RemovableSingularityLean.RemovalCriteria.GrowthAnnulusSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-radius mass in dyadic annuli

§7. Keep the angular mass on a slightly
larger ball than the support of the given Lipschitz test. Thus no
support restriction is needed on its smooth approximants. The larger
annuli have overlap at most four.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal

private theorem full_turn_window_margin {R a : ℝ} (hR : 0 < R) (hR' : 2*R ≤ 1)
    (ha : a ≤ 1/200) :
    let V := {x : E3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R} ∩ ball 0 (3/16)
    let W := {x : E3 | R/4 < ‖x‖ ∧ ‖x‖ < 4*R}
    ∃ K : Set E3, IsCompact K ∧ K ⊆ P₀ ∩ ball (0 : E3) (1/4) ∧ K ⊆ W ∧
      ∀ x ∈ V, closedBall x (3*(2*R*a)) ⊆ K := by
  intro V W
  let K := {x : E3 | R/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3*R} ∩ closedBall 0 (7/32)
  have hc : IsClosed {x : E3 | R/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3*R} :=
    isClosed_Icc.preimage continuous_norm
  refine ⟨K,(isCompact_closedBall _ _).inter_left hc,?_,?_,?_⟩
  · intro x hx
    have hu := mem_closedBall_zero_iff.mp hx.2
    exact ⟨⟨mem_ball_zero_iff.mpr (by linarith only [hu]),
      norm_pos_iff.mp ((half_pos hR).trans_le hx.1.1)⟩,
      mem_ball_zero_iff.mpr (by linarith only [hu])⟩
  · intro x hx
    exact ⟨by linarith only [hR,hx.1.1],by linarith only [hR,hx.1.2]⟩
  rintro x ⟨⟨hl,hu⟩,hx⟩ y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  have hd := abs_le.mp ((abs_norm_sub_norm_le y x).trans hy)
  have hh := mul_le_mul_of_nonneg_left ha hR.le
  exact ⟨⟨by linarith only [hR,hl,hd.1,hh],by linarith only [hR,hu,hd.2,hh]⟩,
    mem_closedBall_zero_iff.mpr (by linarith only [hR',mem_ball_zero_iff.mp hx,hd.2,hh])⟩

private theorem full_turn_annulus {F : E3 → E3 → ℝ} {S : Set E3} {B τ a ε : ℝ}
    {w χ : E3 → ℝ} (hwindow : ∀ {S V K : Set E3} {d t ε : ℝ} {w : E3 → ℝ},
      embedded_surface S → proper_in S P₀ → stationary F S P₀ →
      IsCompact K → K ⊆ P₀ ∩ ball (0 : E3) (1/4) →
      (∀ x ∈ S ∩ V, closedBall x (3*t) ⊆ K) → 0 < t → t ≤ d → t ≤ τ → 0 < ε →
      ContDiff ℝ 1 w →
      (∫⁻ y in {x ∈ S ∩ V | cappedRadius S d x < t}, E (w y ^ 2) ∂μ) ≤
        E (B*t^2) * ∫⁻ y in S ∩ K, E (fullTurnAreaCost S ε w y) ∂μ)
    (hs : embedded_surface S) (hp : proper_in S P₀) (hstat : stationary F S P₀)
    (ha : a ∈ Ioc (0:ℝ) (1/200)) (haτ : a ≤ τ) (hε : 0 < ε)
    (hw : ContDiff ℝ 1 w)
    (hχ : ∀ x ∈ S, χ x ≤ 1 ∧ (0 < χ x → ‖x‖ < 3/16 ∧ relativeCurvatureRadius S x < a))
    (j : ℕ) :
    (∫⁻ x in S ∩ growthAnnulus j, E (‖x‖ ^ (-2 : ℝ) * (χ x * w x ^ 2)) ∂μ) ≤
      E (B*(2*a)^2) * ∫⁻ x in S ∩ initialWide j, E (fullTurnAreaCost S ε w x) ∂μ := by
  let R := growthRadius j / 2
  have hr : 0 < R := half_pos (Real.exp_pos _)
  have he : 2*R = growthRadius j := mul_div_cancel₀ _ two_ne_zero
  have hr' : 2*R ≤ 1 := by
    rw [he]
    simpa [growthRadius] using growth_radius_anti (Nat.zero_le j)
  let t := 2*R*a
  let V := {x : E3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R} ∩ ball 0 (3/16)
  let D := {x ∈ S ∩ V | cappedRadius S (R/100) x < t}
  obtain ⟨K,hK,hku,hkw,hmargin⟩ := full_turn_window_margin hr hr' ha.2
  have ht := mul_pos (mul_pos zero_lt_two hr) ha.1
  have htd : 2*R*a ≤ R/100 := by linarith only [mul_le_mul_of_nonneg_left ha.2 hr.le]
  have hwin := hwindow (V := V) hs hp hstat hK hku (fun x hx => hmargin x hx.2)
    ht htd ((mul_le_of_le_one_left ha.1.le hr').trans haτ) hε hw
  have hm : MeasurableSet (growthAnnulus j) :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  let g := fun x => E (R ^ (-2 : ℝ)) * E (w x ^ 2)
  calc
    _ ≤ ∫⁻ x in S ∩ growthAnnulus j, D.indicator g x ∂μ := by
      apply setLIntegral_mono' ((measurableSet_gap_surface hs).inter hm)
      intro x hx
      by_cases h : 0 < χ x
      · obtain ⟨h₁,h₂⟩ := (hχ x hx.1).2 h
        have hx' : R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R := ⟨hx.2.1.le,hx.2.2.trans_eq he.symm⟩
        have hxD : x ∈ D := ⟨⟨hx.1,hx',mem_ball_zero_iff.mpr h₁⟩,
          (mass_annulus_radius hr ha.1 ⟨⟨hx.1,hx'⟩,h₂⟩).2⟩
        unfold g
        rw [indicator_of_mem hxD,← ENNReal.ofReal_mul
          (Real.rpow_nonneg hr.le _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul
          (Real.rpow_le_rpow_of_nonpos hr hx'.1 (by norm_num))
          (mul_le_of_le_one_left (sq_nonneg _) (hχ x hx.1).1)
          (mul_nonneg h.le (sq_nonneg _)) (Real.rpow_nonneg hr.le _))
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonpos_of_nonpos_of_nonneg
          (not_lt.mp h) (sq_nonneg _)))]
        exact zero_le
    _ ≤ ∫⁻ x in D, g x ∂μ := (setLIntegral_le_lintegral _ _).trans (lintegral_indicator_le _ _)
    _ ≤ E (R ^ (-2 : ℝ)) * (E (B*t^2) *
          ∫⁻ x in S ∩ K, E (fullTurnAreaCost S ε w x) ∂μ) := by
      unfold g
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right hwin _
    _ ≤ _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        Real.rpow_neg hr.le,Real.rpow_two,show (R^2)⁻¹ * (B*t^2) = B*(2*a)^2 by
          unfold t
          field_simp]
      exact mul_le_mul_right (lintegral_mono_set (inter_subset_inter_right _ hkw)) _

/-- The polar area cost controls mass on a fixed relative sublevel.
The same threshold works for every smooth test and every ε > 0. -/
theorem full_turn_annuli {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ B τ : ℝ, 0 < B ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ {S : Set E3} {a ε : ℝ} {w χ : E3 → ℝ},
      embedded_surface S → proper_in S P₀ → stationary F S P₀ →
      a ∈ Ioc (0:ℝ) τ → 0 < ε → ContDiff ℝ 1 w →
      (∀ x ∈ S, χ x ≤ 1 ∧ (0 < χ x → ‖x‖ < 3/16 ∧ relativeCurvatureRadius S x < a)) →
      (∫⁻ x in S, E (‖x‖ ^ (-2 : ℝ) * (χ x * w x ^ 2)) ∂μ) ≤
        E (B*a^2) * ∫⁻ x in S, E (fullTurnAreaCost S ε w x) ∂μ := by
  obtain ⟨B,τ,hB,hτ,hwindow⟩ := full_turn_window hl hb hh hf hell
  refine ⟨16*B,min τ (1/200),by positivity,lt_min hτ (by norm_num),
    (min_le_right _ _).trans (by norm_num),?_⟩
  intro S a ε w χ hs hp hstat ha hε hw hχ
  have hc : S ⊆ ⋃ j, S ∩ growthAnnulus j := by
    intro x hx
    have hn := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one hn (mem_ball_zero_iff.mp (hp.1 hx).1).le
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    refine mem_iUnion.mpr ⟨j,hx,?_⟩
    rw [growthAnnulus,growthRadius,← mul_neg,Real.exp_nat_mul,Real.exp_neg,
      Real.exp_log zero_lt_two,← one_div]
    rw [pow_succ,mul_one_div] at hj
    exact ⟨hj,hj'⟩
  have h := full_turn_annulus hwindow hs hp hstat
    ⟨ha.1,ha.2.trans (min_le_right _ _)⟩ (ha.2.trans (min_le_left _ _)) hε hw hχ
  let G := fun x => E (fullTurnAreaCost S ε w x)
  have he : E (16 * B * a ^ 2) = E (B*(2*a)^2) * 4 := by
    rw [show 16*B*a^2 = B*(2*a)^2*4 by ring,
      ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [he,mul_assoc]
  refine (lintegral_mono_set hc).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine le_trans ?_ (mul_le_mul_right (initial_overlap S G μ (measurableSet_gap_surface hs)) _)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum h

end RemovableSingularityLean.StableRemoval
