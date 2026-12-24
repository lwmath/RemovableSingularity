/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFAreaMetric
import RemovableSingularityLean.LocalGeometry.ChartComparison
import Mathlib.Tactic.NormNum

/-!
# Area comparison with a tangent plane

§2. The tangent map on each sufficiently small patch is
nearly isometric for the two induced distances. Its area multiplier
is the Jacobian at the chosen point.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Metric Filter Bundle
open scoped Topology ENNReal Bundle ContDiff Manifold RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  {f : Plane → N} {k : Set Plane} {a : Plane}

variable [MeasurableSpace N] [BorelSpace N]

omit [ChartedSpace E3 N] [RiemannianBundle (fun x : N => TangentSpace I₃ x)] in
private theorem sf_compare_images {A : Plane →L[ℝ] E3} {s : Set Plane} {K : ℝ} (hK : 0 ≤ K)
    (hi : Function.Injective A)
    (hd : ∀ y ∈ s, ∀ z ∈ s,
      edist (f y) (f z) ≤ ENNReal.ofReal K ^ 2 * edist (A y) (A z) ∧
      edist (A y) (A z) ≤ ENNReal.ofReal K ^ 2 * edist (f y) (f z)) :
    surfaceMeasure N (f '' s) ≤ ENNReal.ofReal K ^ 4 * surfaceMeasure E3 (A '' s) ∧
    surfaceMeasure E3 (A '' s) ≤ ENNReal.ofReal K ^ 4 * surfaceMeasure N (f '' s) := by
  let F := f ∘ Function.invFun A
  have he (y : Plane) : F (A y) = f y := congrArg f (Function.leftInverse_invFun hi y)
  have heq : F '' (A '' s) = f '' s := by
    rw [← image_comp]
    exact EqOn.image_eq (fun y _ => he y)
  have hh : ENNReal.ofReal (K ^ 2) = ENNReal.ofReal K ^ 2 := ENNReal.ofReal_pow hK _
  have hp : ENNReal.ofReal K ^ 4 = ENNReal.ofReal (K ^ 2) ^ 2 := by rw [hh,← pow_mul]
  rw [← heq,hp]
  constructor
  · refine (chart_area_le (f := F) (g := id) (s := A '' s) (sq_nonneg K) ?_).trans_eq ?_
    · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
      rw [he,he,hh]
      exact (hd y hy z hz).1
    · rw [image_id]
  · suffices surfaceMeasure E3 (id '' (A '' s)) ≤
        ENNReal.ofReal (K ^ 2) ^ 2 * surfaceMeasure N (F '' (A '' s)) by rwa [image_id] at this
    apply chart_area_le (sq_nonneg K)
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [he,he,hh]
    exact (hd y hy z hz).2

variable [IsManifold I₃ ∞ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [IsRiemannianManifold I₃ N]

theorem sf_area_compare
    (hf : ContMDiffAt I₂ I₃ 1 f a) (hi : Function.Injective (mfderiv I₂ I₃ f a))
    {K : ℝ} (hK : 1 < K) :
    ∃ U : Set Plane, IsOpen U ∧ a ∈ U ∧ ∀ s : Set Plane, MeasurableSet s → s ⊆ U →
      surfaceMeasure N (f '' s) ≤ ENNReal.ofReal K ^ 5 * sfParamArea f s ∧
      sfParamArea f s ≤ ENNReal.ofReal K ^ 5 * surfaceMeasure N (f '' s) := by
  obtain ⟨A,U,hA,ho,ha,hd⟩ := sf_metric_comparison hf hi hK
  have hpos := sfJac_pos hi
  have hiA : Function.Injective A := LinearMap.ker_eq_bot.mp
    (not_not.mp (LinearMap.normDet_eq_zero_iff_ker_ne_bot.not.mp (hA.trans_ne hpos.ne')))
  have hlt : sfJac f a < K * sfJac f a := lt_mul_of_one_lt_left hpos hK
  have hj := continuousAt_sfJac hf
  have hn : ∀ᶠ y in 𝓝 a, sfJac f a < K * sfJac f y ∧ sfJac f y < K * sfJac f a :=
    (continuousAt_const.eventually_lt (hj.const_mul K) hlt).and
      (hj.eventually_lt continuousAt_const hlt)
  obtain ⟨V,hV,hv,hav⟩ := _root_.mem_nhds_iff.mp hn
  refine ⟨U ∩ V,ho.inter hv,⟨ha,hav⟩,fun s hs hsub => ?_⟩
  have hk := zero_le_one.trans hK.le
  obtain ⟨h₁,h₂⟩ := sf_compare_images (f := f) (s := s) hk hiA
    (fun y hy z hz => hd y (hsub hy).1 z (hsub hz).1)
  have hμ : surfaceMeasure E3 (A '' s) =
      ∫⁻ _ in s, ENNReal.ofReal (sfJac f a) ∂surfaceMeasure Plane := by
    rw [setLIntegral_const,gap_linear_area,hA]
  constructor
  · rw [pow_succ, mul_assoc]
    refine h₁.trans (mul_le_mul_right ?_ _)
    rw [hμ,sfParamArea,withDensity_apply _ hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal (hV (hsub hy).2).1.le
  · rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_right h₂ _)
    rw [hμ,sfParamArea,withDensity_apply _ hs,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [← ENNReal.ofReal_mul hk]
    exact ENNReal.ofReal_le_ofReal (hV (hsub hy).2).2.le

end RemovableSingularityLean.LocalGeometry
