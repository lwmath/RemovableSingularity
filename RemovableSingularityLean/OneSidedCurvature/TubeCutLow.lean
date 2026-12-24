/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightMargin
public import RemovableSingularityLean.LocalGeometry.LogGapGeometricField
public import Mathlib.Topology.Algebra.Support
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting the low-height estimate to the selected set

The cutoff is one on the selected set. Compact relative support
ensures integrability of the numerator on the larger set. Divide
by the squared height scale before using the lower integrals.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter MeasureTheory LocalGeometry
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

private theorem tube_cut_numerator {S U A : Set E3} {ζ f : E3 → ℝ}
    (hs : embedded_surface S) (ho : IsOpen U) (hp : proper_in S U)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hf : ContinuousOn f S)
    (hl : ∃ b, LipschitzOnWith b ζ S) (hc : HasCompactSupport (S.domRestrict ζ)) :
    IntegrableOn (fun x => ζ x ^ 2 * f x ^ 2) A μ := by
  let Z := Subtype.val '' tsupport (S.domRestrict ζ)
  have hz : IsCompact Z := hc.isCompact.image continuous_subtype_val
  have hzs : Z ⊆ S := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨V,hV,hZV,hVU⟩ := exists_compact_between hz ho (hzs.trans hp.1)
  let G := fun x => ζ x ^ 2 * f x ^ 2
  obtain ⟨_,hb⟩ := hl
  have hG : ContinuousOn G S := (hb.continuousOn.pow 2).mul (hf.pow 2)
  have hfin : (∫⁻ y in S ∩ V, E (G y) ∂μ) < ⊤ := by
    refine weight_compact_finite hs hp hV hVU fun K hk hks => ?_
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hG.mono hks)
    exact ⟨C,fun y hy => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC y hy))⟩
  have hi : IntegrableOn G (S ∩ V) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hG.mono inter_subset_left).aestronglyMeasurable
        ((measurableSet_gap_surface hs).inter hV.measurableSet)) ?_).mp hfin.ne
    exact Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine hi.of_forall_sdiff_eq_zero hA fun x hx => ?_
  have hζ : ζ x = 0 := by
    by_contra hn
    exact hx.2 ⟨ha hx.1,interior_subset (hZV ⟨⟨x,ha hx.1⟩,subset_tsupport _ hn,rfl⟩)⟩
  simp [G,hζ]

theorem tube_cut_low {S U A T : Set E3} {ζ f : E3 → ℝ} {K t : ℝ}
    (hs : embedded_surface S) (ho : IsOpen U) (hp : proper_in S U)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hT : MeasurableSet T) (hts : T ⊆ A)
    (hf : ContinuousOn f S) (hl : ∃ b, LipschitzOnWith b ζ S)
    (hc : HasCompactSupport (S.domRestrict ζ)) (he : ∀ x ∈ T, ζ x = 1)
    (hk : 0 < K) (ht : 0 < t)
    (h : (∫ x in A, ζ x ^ 2 * f x ^ 2 ∂μ) ≤
      K * (2 * t) ^ 2 * ∫ x in A, ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2 ∂μ) :
    (∫⁻ x in T, E (f x ^ 2 / t ^ 2) ∂μ) ≤
      E (4 * K) * ∫⁻ x in A, E (ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2) ∂μ := by
  let G := fun x => ζ x ^ 2 * f x ^ 2
  let R := fun x => ζ x ^ 2 + ‖gapBaseGradient S ζ x‖ ^ 2
  have hi : IntegrableOn G A μ := tube_cut_numerator hs ho hp hA ha hf hl hc
  have hlhs : (∫⁻ x in T, E (f x ^ 2 / t ^ 2) ∂μ) ≤ ∫⁻ x in A, E (G x / t ^ 2) ∂μ := by
    refine le_trans ?_ (lintegral_mono_set hts)
    refine setLIntegral_mono' hT fun x hx => ?_
    simp only [G,he x hx,one_pow,one_mul,le_refl]
  have hrhs : E (∫ x in A, R x ∂μ) ≤ ∫⁻ x in A, E (R x) ∂μ := by
    by_cases hj : IntegrableOn R A μ
    · exact (ofReal_integral_eq_lintegral_ofReal hj
        (Eventually.of_forall fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))).le
    rw [integral_undef hj,ENNReal.ofReal_zero]
    exact zero_le
  refine hlhs.trans (le_trans ?_ (mul_le_mul_right hrhs _))
  have hn : ∀ᵐ x ∂(μ).restrict A, 0 ≤ G x / t ^ 2 :=
    Eventually.of_forall fun x => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const (t ^ 2)) hn,integral_div,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * K)]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (by positivity : 0 < t ^ 2)).mpr
  exact h.trans_eq (by unfold R; ring)

end RemovableSingularityLean.OneSidedCurvature
