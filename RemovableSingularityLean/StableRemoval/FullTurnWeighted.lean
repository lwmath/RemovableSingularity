/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import RemovableSingularityLean.StableRemoval.FullTurnPreserving
public import RemovableSingularityLean.StableRemoval.FullTurnTilt
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.LocalGeometry.SVLimit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.NormNum

public section

/-!
# The cost of a single orbit

§7. Integrating the change of a smooth test
on each initial segment gives a common lower bound for its absolute
value along the orbit. Apply it to the curvature integral before
squaring. This keeps a single power of the energy of the test.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux
open scoped RealInnerProductSpace ContDiff

variable {T : ℝ} {S : Set E3} {N : E3 → E3} {u : E3 → ℝ} {X : ℝ → E3}

private theorem full_turn_segment {w W G : ℝ → ℝ}
    (hg : ContinuousOn G (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt w (W t) t ∧ ‖W t‖ ≤ G t)
    (hw : ContinuousOn W (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, |w t - w 0| ≤ ∫ s in Ioc 0 T, G s := by
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hi : IntegrableOn W (Ioc 0 t) := (hw.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : ContinuousOn w (Icc 0 t) := fun s hs =>
    (hd s (hsub hs)).1.continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc
    (fun s hs => (hd s (hsub (Ioo_subset_Icc_self hs))).1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hi)
  rw [← he,intervalIntegral.integral_of_le ht.1,← Real.norm_eq_abs]
  have hiG : IntegrableOn G (Ioc 0 T) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
  refine (norm_integral_le_of_norm_le (hiG.mono_set hs) ?_).trans
    (setIntegral_mono_set hiG ?_ (Eventually.of_forall fun _ h => hs h))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h using
      (hd s (Ioc_subset_Icc_self (hs h))).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h using
    (norm_nonneg _).trans (hd s (Ioc_subset_Icc_self h)).2

private theorem full_turn_weighted {w K G : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 T)) (hk : ContinuousOn K (Icc 0 T))
    (hK : ∀ t, 0 ≤ K t) (hg : ContinuousOn G (Icc 0 T)) (hG : ∀ t, 0 ≤ G t)
    (hd : ∀ t ∈ Icc 0 T, |w t - w 0| ≤ ∫ s in Ioc 0 T, G s) :
    let Δ := ∫ t in Ioc 0 T, K t
    let B := ∫ t in Ioc 0 T, |w t| * K t + G t
    |w 0| * min 1 Δ ≤ B ∧ ∀ t ∈ Icc 0 T, |w t - w 0| ≤ B := by
  intro Δ B
  let D := ∫ t in Ioc 0 T, G t
  let P := ∫ t in Ioc 0 T, |w t| * K t
  have hp : 0 ≤ P := integral_nonneg fun t => mul_nonneg (abs_nonneg _) (hK t)
  have hc : IntegrableOn (fun t => |w t| * K t) (Ioc 0 T) := (hw.abs.mul hk).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : B = P + D := integral_add hc (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [he]
  refine ⟨?_,fun t ht => (hd t ht).trans (le_add_of_nonneg_left hp)⟩
  let m := max (|w 0|-D) 0
  have hmin (t) (ht : t ∈ Icc 0 T) : m ≤ |w t| := by
    refine max_le ?_ (abs_nonneg _)
    have h := abs_sub_abs_le_abs_sub (w 0) (w t)
    rw [abs_sub_comm] at h
    linarith only [h,show |w t - w 0| ≤ D from hd t ht]
  have hm : m * Δ ≤ P := by
    unfold Δ
    rw [← integral_const_mul]
    refine integral_mono_ae ((hk.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _) hc ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
      mul_le_mul_of_nonneg_right (hmin t (Ioc_subset_Icc_self ht)) (hK t)
  have hD : 0 ≤ D := integral_nonneg hG
  have hΔ : 0 ≤ Δ := integral_nonneg hK
  calc
    _ ≤ (m+D) * min 1 Δ := mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add.mp (le_max_left _ _)) (le_min zero_le_one hΔ)
    _ ≤ m * Δ + D := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_right _ _))
        (mul_le_of_le_one_right hD (min_le_left _ _))
    _ ≤ _ := add_le_add_left hm _

private theorem full_turn_square {P G : ℝ → ℝ} (hT : 0 < T)
    (hp : ContinuousOn P (Icc 0 T)) (hg : ContinuousOn G (Icc 0 T)) :
    (∫ t in Ioc 0 T, P t + G t) ^ 2 ≤ 2*T * ∫ t in Ioc 0 T, G t ^ 2 + P t ^ 2 := by
  let B := ∫ t in Ioc 0 T, P t + G t
  have h₁ : IntegrableOn (fun t => P t + G t) (Ioc 0 T) :=
    (hp.add hg).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₂ : IntegrableOn (fun t => G t ^ 2 + P t ^ 2) (Ioc 0 T) :=
    ((hg.pow 2).add (hp.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : IntegrableOn (fun _ => B^2) (Ioc 0 T) := integrable_const _
  have hpt (t) : 2*T*B*(P t+G t) ≤ B^2 + 2*T^2*(G t^2 + P t^2) := by
    linarith only [sq_nonneg (B-T*(P t+G t)),sq_nonneg (T*(P t-G t))]
  have h := integral_mono (h₁.const_mul (2*T*B)) (hi.add (h₂.const_mul (2*T^2))) hpt
  rw [integral_const_mul,integral_add' hi (h₂.const_mul _),integral_const_mul,
    setIntegral_const,Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hT
  unfold B at h
  linarith only [h]

/-- Both the truncated curvature integral weighted at the starting
point and every test increment cost at most twice the duration times
the same integrated energy density. -/
theorem full_turn_trajectory (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hT : 0 < T) (hu : ContDiff ℝ 1 u)
    (hm : MapsTo X (Icc 0 T) S)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt X (tubeCross (N (X t)) (X t)) t) :
    let Δ := ∫ t in Ioc 0 T, ‖X t‖ * gapBaseCurvature S (X t)
    let E := ∫ t in Ioc 0 T, ‖X t‖ ^ 2 * ‖gapBaseGradient S u (X t)‖ ^ 2 +
      u (X t) ^ 2 * ‖X t‖ ^ 2 * gapBaseCurvature S (X t) ^ 2
    u (X 0) ^ 2 * min 1 Δ ^ 2 ≤ 2*T*E ∧
      ∀ t ∈ Icc 0 T, (u (X t) - u (X 0))^2 ≤ 2*T*E := by
  intro Δ E
  let w := u ∘ X
  let K := fun t => ‖X t‖ * gapBaseCurvature S (X t)
  let G := fun t => ‖X t‖ * ‖gapBaseGradient S u (X t)‖
  let W := fun t => fderiv ℝ u (X t) (tubeCross (N (X t)) (X t))
  have hx : ContinuousOn X (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hw : ContinuousOn w (Icc 0 T) := hu.continuous.comp_continuousOn hx
  have hk : ContinuousOn K (Icc 0 T) := hx.norm.mul ((continuousOn_gapBaseCurvature hs).comp hx hm)
  have hg : ContinuousOn G (Icc 0 T) :=
    hx.norm.mul (((higher_gradient_continuous hs hu).comp hx hm).norm)
  have hW : ContinuousOn W (Icc 0 T) :=
    ((hu.continuous_fderiv one_ne_zero).comp_continuousOn hx).clm_apply
      ((tubeCrossL.continuous.comp_continuousOn (hc.comp hx hm)).clm_apply hx)
  have hbound (t) (ht : t ∈ Icc 0 T) : HasDerivAt w (W t) t ∧ ‖W t‖ ≤ G t := by
    refine ⟨(hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hd t ht),?_⟩
    have hxt := hm ht
    obtain ⟨g,hg',he⟩ := flux_normal_chart hs hxt (hc _ hxt)
      (by filter_upwards [self_mem_nhdsWithin] with x h using hn x h)
    let v := tubeCross (N (X t)) (X t)
    have ho : ⟪N (X t),v⟫ = 0 := by
      rw [real_inner_comm]
      simp [v,EuclideanSpace.inner_eq_star_dotProduct,tubeCross]
    have hv : ‖v‖ ≤ ‖X t‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [show v = tubeCross (N (X t)) (X t) from rfl,tubeCross_norm_sq,(hn _ hxt).1,one_pow,one_mul]
      exact sub_le_self _ (sq_nonneg _)
    have heq : ⟪gapBaseGradient S u (X t),v⟫ = W t := by
      rw [higher_gradient_local hs hxt hg' (hu.differentiable one_ne_zero _),
        ← he.self_of_nhdsWithin hxt,inner_sub_left,real_inner_smul_left,ho,mul_zero,
        sub_zero,inner_gradient_left]
    rw [Real.norm_eq_abs,← heq]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_comm _ _))
  obtain ⟨h₁,h₂⟩ := full_turn_weighted hw hk
    (fun _ => mul_nonneg (norm_nonneg _) (gapBaseCurvature_nonneg _ _))
    hg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (full_turn_segment hg hbound hW)
  have he : (∫ t in Ioc 0 T, |w t| * K t + G t)^2 ≤ 2*T*E := by
    refine (full_turn_square hT (hw.abs.mul hk) hg).trans_eq ?_
    unfold E
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    simp only [G,K,w,Function.comp_apply,Pi.mul_apply,mul_pow,sq_abs]
    ring
  have hΔ : 0 ≤ Δ := integral_nonneg (fun _ =>
    mul_nonneg (norm_nonneg _) (gapBaseCurvature_nonneg _ _))
  constructor
  · have h := (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (le_min zero_le_one hΔ)) h₁ 2).trans he
    simpa only [w,Function.comp_apply,mul_pow,sq_abs] using! h
  intro t ht
  have h := (pow_le_pow_left₀ (abs_nonneg _) (h₂ t ht) 2).trans he
  simpa only [w,Function.comp_apply,sq_abs] using! h

end RemovableSingularityLean.StableRemoval

/-!
# Weighted curvature along a full turn

§7 and the first estimate in §7. Integrate the orbit
inequalities in radial area, using invariance at each time. Approximate
the compact Lipschitz test in the surface jet and use invariance once
more for the value at the translated point.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff ENNReal

local notation "μ" => radialMeasure
local notation "P₀" => ball (0 : E3) 1 \ {(0 : E3)}

variable {S k : Set E3} {N : E3 → E3} {Φ : ℝ → E3 → E3} {f E : E3 → ℝ} {T : ℝ}

theorem full_turn_finite_radial (hs : embedded_surface S) (hk : IsCompact k) (hks : k ⊆ S)
    (h₀ : (0 : E3) ∉ k) : IsFiniteMeasure ((μ).restrict k) := by
  have hc : ContinuousOn (fun x : E3 => ‖x‖ ^ (-2 : ℝ)) k :=
    continuous_norm.continuousOn.rpow_const (fun x hx =>
      .inl (norm_ne_zero_iff.mpr (fun h => h₀ (h ▸ hx))))
  have hi : IntegrableOn (fun _ => (1 : ℝ)) k μ :=
    ((full_turn_radial_change hk.measurableSet _).1).mpr
      (sv_integrable hk.measurableSet (full_turn_finite_area hs hk hks)
        (hc.mul continuousOn_const) hk (Subset.refl _) (fun _ hx _ => hx))
  rw [isFiniteMeasure_restrict]
  have h := (integrableOn_const_iff (C := (1 : ℝ))).mp hi
  exact (h.resolve_left (by simp)).ne

private theorem full_turn_average [IsFiniteMeasure ((μ).restrict k)]
    (hk : IsCompact k) (hT : 0 < T)
    (hc : Continuous (Function.uncurry Φ)) (hm : ∀ t, MapsTo (Φ t) k k)
    (hp : ∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k))
    (he : ContinuousOn E k) :
    let H := fun x => ∫ t in Ioc 0 T, E (Φ t x)
    ContinuousOn H k ∧ IntegrableOn H k μ ∧
      (∫ x in k, H x ∂μ) = T * ∫ x in k, E x ∂μ := by
  intro H
  let G := fun x t => E (Φ t x)
  have hcG : ContinuousOn (Function.uncurry G) (k ×ˢ Icc 0 T) :=
    he.comp (hc.comp continuous_swap).continuousOn (fun p h => hm p.2 h.1)
  have hi : Integrable (Function.uncurry G) (((μ).restrict k).prod (volume.restrict (Ioc 0 T))) := by
    have hu := (hcG.integrableOn_compact («μ» := ((μ).restrict k).prod volume)
      (hk.prod isCompact_Icc)).mono_set (prod_mono (Subset.refl _) Ioc_subset_Icc_self)
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_restrict hk.measurableSet,
      inter_self] at hu
    exact hu
  refine ⟨?_,hi.integral_prod_left,?_⟩
  · intro x hx
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn he
    refine tendsto_integral_filter_of_dominated_convergence (F := G) (f := G x)
      («μ» := volume.restrict (Ioc 0 T)) (fun _ => B) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have ha : Continuous (G y) := continuousOn_univ.mp
        (he.comp (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
          (fun s _ => hm s hy))
      exact ha.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Eventually.of_forall fun t => hB _ (hm t hy)
    filter_upwards with t
    have h : ContinuousOn (fun y => E (Φ t y)) k :=
      he.comp (hc.comp (continuous_const.prodMk continuous_id)).continuousOn (hm t)
    exact h x hx
  have hEq (t : ℝ) : (∫ x in k, G x t ∂μ) = ∫ x in k, E x ∂μ := by
    have ha : AEStronglyMeasurable E (((μ).restrict k).map (Φ t)) := by
      rw [(hp t).map_eq]
      exact he.aestronglyMeasurable hk.measurableSet
    exact (integral_map (hp t).measurable.aemeasurable ha).symm.trans
      (by rw [(hp t).map_eq])
  change (∫ x in k, (∫ t in Ioc 0 T, G x t) ∂μ) = _
  rw [integral_integral_swap hi]
  simp only [hEq,setIntegral_const,Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul]

private theorem full_turn_smooth_average [IsFiniteMeasure ((μ).restrict k)]
    (hs : embedded_surface S) (hk : IsCompact k) (hks : k ⊆ S)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hT : 0 < T) (hφ : Continuous (Function.uncurry Φ)) (h0 : Φ 0 = id)
    (hm : ∀ t, MapsTo (Φ t) k k)
    (hp : ∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k))
    (hd : ∀ x ∈ k, ∀ t, HasDerivAt (fun s => Φ s x) (tubeCross (N (Φ t x)) (Φ t x)) t)
    (hu : ContDiff ℝ 1 f) :
    let Δ := fun x => ∫ t in Ioc 0 T, ‖Φ t x‖ * gapBaseCurvature S (Φ t x)
    let E := fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S f x‖ ^ 2 +
      f x ^ 2 * ‖x‖ ^ 2 * gapBaseCurvature S x ^ 2
    (∫ x in k, f x ^ 2 * min 1 (Δ x) ^ 2 ∂μ) ≤ 2*T^2 * (∫ x in k, E x ∂μ) ∧
      ∀ s ∈ Icc 0 T, (∫ x in k, (f (Φ s x) - f x)^2 ∂μ) ≤ 2*T^2 * (∫ x in k, E x ∂μ) := by
  intro Δ E
  have hr : ContinuousOn (fun x : E3 => ‖x‖ ^ 2) k := continuous_norm.continuousOn.pow 2
  have he : ContinuousOn E k :=
    (hr.mul (((higher_gradient_continuous hs hu).mono hks).norm.pow 2)).add
      (((hu.continuous.continuousOn.pow 2).mul hr).mul (((continuousOn_gapBaseCurvature hs).mono hks).pow 2))
  have hΔ : ContinuousOn Δ k := (full_turn_average hk hT hφ hm hp
    (continuous_norm.continuousOn.mul ((continuousOn_gapBaseCurvature hs).mono hks))).1
  obtain ⟨_,hi,hE⟩ := full_turn_average hk hT hφ hm hp he
  let H := fun x => ∫ t in Ioc 0 T, E (Φ t x)
  have h (x) (hx : x ∈ k) := full_turn_trajectory (X := fun t => Φ t x)
    hs hc hn hT hu (fun t _ => hks (hm t hx)) (fun t _ => hd x hx t)
  have aux {F : E3 → ℝ} (hF : ContinuousOn F k)
      (hpt : ∀ x ∈ k, F x ≤ 2*T * H x) :
      (∫ x in k, F x ∂μ) ≤ 2*T^2 * ∫ x in k, E x ∂μ := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hF
    have hfi : IntegrableOn F k μ := Integrable.mono' (integrable_const B)
      (hF.aestronglyMeasurable hk.measurableSet)
      (by filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hB x hx)
    refine (integral_mono_ae hfi (hi.const_mul (2*T)) (by
      filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hpt x hx)).trans_eq ?_
    rw [integral_const_mul,hE]
    ring
  constructor
  · apply aux ((hu.continuous.continuousOn.pow 2).mul (((continuousOn_const (c := (1:ℝ))).inf hΔ).pow 2))
    intro x hx
    simpa only [h0,id_eq] using! (h x hx).1
  intro s hs'
  have hc' : Continuous (Φ s) := hφ.comp (continuous_const.prodMk continuous_id)
  apply aux (((hu.continuous.comp hc').sub hu.continuous).pow 2).continuousOn
  intro x hx
  simpa only [h0,id_eq] using! (h x hx).2 s hs'


private theorem full_turn_lip_on_band [IsFiniteMeasure ((μ).restrict k)]
    (hs : embedded_surface S) (hk : IsCompact k) (hks : k ⊆ S)
    (hl : ∃ L, LipschitzOnWith L f S) (hsupp : HasCompactSupport (S.domRestrict f)) :
    ∃ v : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (v n)) ∧
      ∀ φ : E3 → E3, Continuous φ → MapsTo φ k k →
      MeasurePreserving φ ((μ).restrict k) ((μ).restrict k) →
      ∀ J : E3 × ((ℝ × E3) × ℝ) → ℝ, ContinuousOn J (k ×ˢ univ) →
        let L := fun (u : E3 → ℝ) x => J (x,(u x,gapBaseGradient S u x),u (φ x))
        Tendsto (fun n => ∫ x in k, L (v n) x ∂μ) atTop (𝓝 (∫ x in k, L f x ∂μ)) := by
  obtain ⟨v,_,B,_,_,hv,_,hb,ht⟩ := higher_lip_approx hs isOpen_univ (subset_univ _) hl hsupp
  refine ⟨v,fun n => (hv n).1,?_⟩
  intro φ hc hm hp J hJ L
  have ha : ∀ᵐ x ∂(μ).restrict k, Tendsto (fun n => (v n x,gapBaseGradient S (v n) x))
      atTop (𝓝 (f x,gapBaseGradient S f x)) := by
    rw [radialMeasure,restrict_withDensity hk.measurableSet]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_of_ae_restrict_of_subset hks ht
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_closedBall (0 : (ℝ × E3) × ℝ) B)).exists_bound_of_continuousOn
    (hJ.mono (prod_mono (Subset.refl _) (subset_univ _)))
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · intro n
    have hu := (hv n).1.continuous
    have hh : ContinuousOn (L (v n)) k := hJ.comp
      (continuousOn_id.prodMk ((hu.continuousOn.prodMk ((higher_gradient_continuous hs
        (hv n).1).mono hks)).prodMk (hu.comp hc).continuousOn)) (fun _ hx => ⟨hx,mem_univ _⟩)
    exact hh.aestronglyMeasurable hk.measurableSet
  · intro n
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    apply hC (x,(v n x,gapBaseGradient S (v n) x),v n (φ x)) ⟨hx,?_⟩
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,
      Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,max_le_iff]
    exact ⟨hb n x (hks hx),(hb n (φ x) (hks (hm hx))).1⟩
  filter_upwards [ae_restrict_mem hk.measurableSet,ha,hp.quasiMeasurePreserving.ae ha]
    with x hx h1 h2
  have ht' : Tendsto (fun n => (x,(v n x,gapBaseGradient S (v n) x),v n (φ x)))
      atTop (𝓝[k ×ˢ univ] (x,(f x,gapBaseGradient S f x),f (φ x))) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds (h1.prodMk_nhds h2.fst_nhds),
      Eventually.of_forall fun _ => ⟨hx,mem_univ _⟩⟩
  exact (hJ _ ⟨hx,mem_univ _⟩).tendsto.comp ht'

/-- The weighted, truncated curvature bound and the uniform transport
bound for compactly supported Lipschitz tests. Both use the same flow,
band, measure and energy density. -/
theorem full_turn_weighted_orbit (hs : embedded_surface S) (hk : IsCompact k)
    (hks : k ⊆ S) (h₀ : (0 : E3) ∉ k)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hT : 0 < T) (hφ : Continuous (Function.uncurry Φ)) (h0 : Φ 0 = id)
    (hm : ∀ t, MapsTo (Φ t) k k)
    (hp : ∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k))
    (hd : ∀ x ∈ k, ∀ t, HasDerivAt (fun s => Φ s x) (tubeCross (N (Φ t x)) (Φ t x)) t)
    (hl : ∃ L, LipschitzOnWith L f S) (hsupp : HasCompactSupport (S.domRestrict f)) :
    let Δ := fun x => ∫ t in Ioc 0 T, ‖Φ t x‖ * gapBaseCurvature S (Φ t x)
    let E := fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S f x‖ ^ 2 +
      f x ^ 2 * ‖x‖ ^ 2 * gapBaseCurvature S x ^ 2
    (∫ x in k, f x ^ 2 * min 1 (Δ x) ^ 2 ∂μ) ≤ 2*T^2 * (∫ x in k, E x ∂μ) ∧
      ∀ s ∈ Icc 0 T, (∫ x in k, (f (Φ s x) - f x)^2 ∂μ) ≤ 2*T^2 * (∫ x in k, E x ∂μ) := by
  intro Δ E
  have := full_turn_finite_radial hs hk hks h₀
  obtain ⟨v,hv,hlim⟩ := full_turn_lip_on_band hs hk hks hl hsupp
  have hb (n) := full_turn_smooth_average hs hk hks hc hn hT hφ h0 hm hp hd (hv n)
  have hc' (s : ℝ) : Continuous (Φ s) := hφ.comp (continuous_const.prodMk continuous_id)
  have hlim' := hlim (Φ 0) (hc' 0) (hm 0) (hp 0)
  let A := k ×ˢ (univ : Set ((ℝ × E3) × ℝ))
  have hi : MapsTo Prod.fst A k := fun _ h => h.1
  have hx : ContinuousOn Prod.fst A := continuous_fst.continuousOn
  have hr := hx.norm.pow 2
  have hu : ContinuousOn (fun p => p.2.1.1 ^ 2) A := continuous_snd.fst.fst.continuousOn.pow 2
  have hκ := (continuousOn_gapBaseCurvature hs).comp hx (fun _ h => hks h.1)
  have ht := hlim' (fun p => ‖p.1‖^2 * ‖p.2.1.2‖^2 +
      p.2.1.1^2 * ‖p.1‖^2 * gapBaseCurvature S p.1 ^ 2)
    ((hr.mul (continuous_snd.fst.snd.continuousOn.norm.pow 2)).add ((hu.mul hr).mul (hκ.pow 2)))
  constructor
  · have hΔ : ContinuousOn Δ k := (full_turn_average hk hT hφ hm hp
      (continuous_norm.continuousOn.mul ((continuousOn_gapBaseCurvature hs).mono hks))).1
    have h := hlim' (fun p => p.2.1.1^2 * min 1 (Δ p.1) ^ 2)
      (hu.mul (((continuousOn_const (c := (1:ℝ))).inf (hΔ.comp hx hi)).pow 2))
    exact le_of_tendsto_of_tendsto' h (ht.const_mul (2*T^2)) (fun n => (hb n).1)
  intro s hst
  have h := hlim (Φ s) (hc' s) (hm s) (hp s) (fun p => (p.2.2-p.2.1.1)^2)
    ((continuous_snd.snd.sub continuous_snd.fst.fst).pow 2).continuousOn
  exact le_of_tendsto_of_tendsto' h (ht.const_mul (2*T^2)) (fun n => (hb n).2 s hst)


private theorem full_turn_support (hp : proper_in S P₀)
    (hs : HasCompactSupport (S.domRestrict f)) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ R < 1 ∧
      ∀ x ∈ S, f x ≠ 0 → x ∈ closedBall (0 : E3) R \ ball (0 : E3) r := by
  let k := (Subtype.val : S → E3) '' tsupport (S.domRestrict f)
  have hk : IsCompact k := hs.image continuous_subtype_val
  have hm (x) (hx : x ∈ S) (hf : f x ≠ 0) : x ∈ k :=
    ⟨⟨x,hx⟩,subset_tsupport (S.domRestrict f) hf,rfl⟩
  have hks : k ⊆ S := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  by_cases he : k.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn he continuous_norm.continuousOn
    obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn he continuous_norm.continuousOn
    refine ⟨‖x‖,‖y‖,norm_pos_iff.mpr (hp.1 (hks hx)).2,hmin hy,
      mem_ball_zero_iff.mp (hp.1 (hks hy)).1,?_⟩
    intro z hz h
    exact ⟨mem_closedBall_zero_iff.mpr (hmax (hm z hz h)),
      fun h' => (not_lt.mpr (hmin (hm z hz h))) (mem_ball_zero_iff.mp h')⟩
  refine ⟨1/2,1/2,by norm_num,le_rfl,by norm_num,?_⟩
  exact fun z hz h => False.elim (he ⟨z,hm z hz h⟩)

/-- The actual weighted turn estimate and the uniform transport bound for
a compactly supported test of small energy. The flow may be chosen
after the support, with no regular-value condition on the cutoff radii. -/
theorem full_turn_weighted_test {C θ : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ L, LipschitzOnWith L f S) (hsupp : HasCompactSupport (S.domRestrict f))
    (he : (∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S f x‖ ^ 2 +
      f x ^ 2 * ‖x‖ ^ 2 * gapBaseCurvature S x ^ 2 ∂μ) ≤ C * θ ^ 2) :
    let T := 2 * π
    ∃ (k : Set E3) (Φ : ℝ → E3 → E3), IsCompact k ∧ k ⊆ S ∧
      (∀ x ∈ S, f x ≠ 0 → x ∈ k) ∧ Φ 0 = id ∧ ContDiff ℝ 1 (Function.uncurry Φ) ∧
      (∀ t, Function.LeftInverse (Φ (-t)) (Φ t)) ∧ (∀ t s x, Φ (t+s) x = Φ t (Φ s x)) ∧
      (∀ t, MeasurePreserving (Φ t) ((μ).restrict k) ((μ).restrict k)) ∧
      (∀ x ∈ k, ∀ t, Φ t x ∈ k ∧ ‖Φ t x‖ = ‖x‖ ∧
        HasDerivAt (fun s => Φ s x) (tubeCross (N (Φ t x)) (Φ t x)) t) ∧
      (∫ x in S, f x ^ 2 *
        min 1 (∫ s in Ioc 0 T, ‖Φ s x‖ * gapBaseCurvature S (Φ s x)) ^ 2 ∂μ) ≤
          2*T^2 * (C * θ^2) ∧
      ∀ s ∈ Icc 0 T, (∫ x in k, (f (Φ s x) - f x)^2 ∂μ) ≤ 2*T^2 * (C * θ^2) := by
  intro T
  obtain ⟨r,R,hr,hrR,hR,hsup⟩ := full_turn_support hp hsupp
  let k := S ∩ (closedBall (0 : E3) R \ ball (0 : E3) r)
  have hk : IsCompact k := hp.isCompact_inter_annulus hr hR
  have hks : k ⊆ S := inter_subset_left
  have h₀ : (0 : E3) ∉ P₀ := fun h => h.2 rfl
  have h₀k : (0 : E3) ∉ k := fun h => h₀ (hp.1 (hks h))
  have hsup' (x) (hx : x ∈ S) (h : f x ≠ 0) : x ∈ k := ⟨hx,hsup x hx h⟩
  obtain ⟨Φ,h0,hφ,hleft,hadd,hpres,hd⟩ := full_turn_preserving hs hp hc hn hr hrR hR
  have hP := fun t => (hpres t).2
  refine ⟨k,Φ,hk,hks,hsup',h0,hφ,hleft,hadd,hP,
    fun x hx t => ⟨(hd x hx t).1,(hd x hx t).2.1,(hd x hx t).2.2.1⟩,?_⟩
  have hT : 0 < T := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨hΔ,hV⟩ := full_turn_weighted_orbit hs hk hks h₀k hc hn hT hφ.continuous h0
    (fun t x hx => (hd x hx t).1) hP (fun x hx t => (hd x hx t).2.2.1) hl hsupp
  have hi := (full_turn_tilt hs hp (isOpen_ball.sdiff isClosed_singleton) h₀ hc hn hl hsupp
    (le_refl 0) zero_le_one).2.2.1
  have hE := (setIntegral_mono_set hi
    (Eventually.of_forall fun x => by dsimp only; positivity)
    (Eventually.of_forall (fun _ hx => hks hx))).trans he
  have hb := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*T^2 by positivity)
  refine ⟨?_,fun t ht => (hV t ht).trans hb⟩
  let F := fun x => f x ^ 2 * min 1 (∫ s in Ioc 0 T, ‖Φ s x‖ * gapBaseCurvature S (Φ s x)) ^ 2
  have hEq : (∫ x in k, F x ∂μ) = ∫ x in S, F x ∂μ := by
    have hu : (∫ x in k, F x ∂(μ).restrict S) = ∫ x in S, F x ∂μ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx h
      have hz : f x = 0 := not_ne_iff.mp (mt (hsup' x hx) h)
      simp only [F,hz,zero_pow (by decide : 2 ≠ 0),zero_mul]
    rwa [Measure.restrict_restrict hk.measurableSet,inter_eq_left.mpr hks] at hu
  exact hEq.ge.trans (hΔ.trans hb)

end RemovableSingularityLean.StableRemoval
