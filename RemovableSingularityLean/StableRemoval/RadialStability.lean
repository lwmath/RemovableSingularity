/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialCost
import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability in radial area

§7. Compact support in a shrinking ball permits a
stability window with uniform constants. The square of the radius in
the energy cancels the density of radial area.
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
local notation "σ" => surfaceMeasure E3
local notation "Jet" => E3 × (ℝ × E3)


private theorem radial_window {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary F S P₀) (hst : stable F S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E3 → ℝ}, (∃ J, LipschitzOnWith J f S) →
      HasCompactSupport (S.domRestrict f) → (∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ 1/8) →
      (∫ x in S, gapBaseCurvature S x^2 * f x^2 ∂σ) ≤
        C * (∫ x in S, ‖gapBaseGradient S f x‖^2 + f x^2 ∂σ) := by
  obtain ⟨J,hJ,hjet⟩ := higher_stability_bounds hf
  refine ⟨(J^2/L+3*J)/(L/2),by positivity,?_⟩
  intro f hLip hk hr
  let k := (Subtype.val : S → E3) '' tsupport (S.domRestrict f)
  have hk' : IsCompact k := hk.isCompact.image continuous_subtype_val
  have hm : k ⊆ S := Subtype.coe_image_subset _ _
  have hφ (x) (hx : x ∈ S) (hz : f x ≠ 0) : x ∈ k :=
    ⟨⟨x,hx⟩,subset_tsupport _ (show (⟨x,hx⟩ : S) ∈ Function.support
      (S.domRestrict f) from hz),rfl⟩
  have hball : k ⊆ ball 0 (1/2) := by
    have hc' : tsupport (S.domRestrict f) ⊆
        (Subtype.val : S → E3) ⁻¹' closedBall 0 (1/8) :=
      closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr (hr x x.property hx))
        (isClosed_closedBall.preimage continuous_subtype_val)
    rintro x ⟨z,hz,rfl⟩
    exact closedBall_subset_ball (by norm_num : (1/8:ℝ) < 1/2) (hc' hz)
  obtain ⟨W,hW,hkW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hk'
    ((isOpen_ball.sdiff isClosed_singleton).inter isOpen_ball)
    (subset_inter (hm.trans hp.1) hball)
  have hkw : k ⊆ S ∩ W := subset_inter hm hkW
  have hφW : HasCompactSupport ((S ∩ W).domRestrict f) := by
    have hcomp : IsCompact ((Subtype.val : (S ∩ W : Set E3) → E3) ⁻¹' k) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
      · exact hk'
      · exact fun y hy => ⟨⟨y,hkw hy⟩,rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => hφ x x.property.1 hx
  obtain ⟨B,hB⟩ := hLip
  have hest := higher_window_stability hL (fun y hy n hu => (hell y hy n hu).1.1)
    (fun y _ => hh y) hf (fun y hy n hu => (hell y hy n hu).2.2)
    hs hp.1 (isOpen_ball.sdiff isClosed_singleton) sdiff_subset hstat hst hW hWc
    (hWU.trans inter_subset_left) (hc.mono inter_subset_left) (fun y hy => hn y hy.1) hJ.le
    (fun y hy => (hjet y (ball_subset_closedBall (hWU (subset_closure hy.2)).2)
      _ (hn y hy.1).1).1)
    (fun y hy => (hjet y (ball_subset_closedBall (hWU (subset_closure hy.2)).2)
      _ (hn y hy.1).1).2) f hφW ⟨B,hB.mono inter_subset_left⟩
  have hz (x) (hx : x ∈ S \ (S ∩ W)) : f x = 0 ∧ gapBaseGradient S f x = 0 := by
    have hnot : x ∉ k := fun h => hx.2 (hkw h)
    have he : f =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hk'.isClosed.isOpen_compl.mem_nhds hnot)] with y hy hy'
      exact not_ne_iff.mp (mt (hφ y hy) hy')
    exact ⟨he.self_of_nhdsWithin hx.1,by
      simp [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hx.1]⟩
  have hmeas := measurableSet_gap_surface hs
  have hsw : S ∩ W ⊆ S := inter_subset_left
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsw
      (fun x hx => by simp [(hz x hx).1]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsw
      (fun x hx => by simp [(hz x hx).1,(hz x hx).2])]
  exact hest

theorem radial_stability {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary F S P₀) (hst : stable F S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E3 → ℝ} {θ : ℝ}, (∃ J, LipschitzOnWith J f S) →
      HasCompactSupport (S.domRestrict f) → θ ≤ 1/8 → (∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ θ) →
      (∫ x in S, f x^2 ∂μ) = 1 →
      let G := fun x => ‖x‖^2 * ‖gapBaseGradient S f x‖^2
      let H := fun x => f x^2 * ‖x‖^2 * gapBaseCurvature S x^2
      IntegrableOn G S μ ∧ IntegrableOn H S μ ∧
        (∫ x in S, H x ∂μ) ≤ C * ((∫ x in S, G x ∂μ) + θ^2) := by
  obtain ⟨C,hC,hbound⟩ := radial_window hL hh hf hell hs hp hstat hst hc hn
  refine ⟨C,hC,?_⟩
  intro f θ hl hk hθ hr hm G H
  have hw := hbound hl hk (fun x hx hz => (hr x hx hz).trans hθ)
  obtain ⟨_,_,hlim⟩ := full_turn_lip_approx hs (isOpen_ball.sdiff isClosed_singleton)
    hp.1 (fun h => h.2 rfl) hl hk
  let V := fun x => ‖x‖^2 * f x^2
  have hiV : IntegrableOn V S μ :=
    (hlim (fun q : Jet => ‖q.1‖^2 * q.2.1^2)
      ((continuousOn_fst.norm.pow 2).mul (continuousOn_snd.fst.pow 2))
      (by intro x _; simp)).2.1
  have hiM : IntegrableOn (fun x => f x^2) S μ :=
    (hlim (fun q : Jet => q.2.1^2) (continuousOn_snd.fst.pow 2) (by intro x _; simp)).2.1
  have hiG : IntegrableOn G S μ :=
    (hlim (fun q : Jet => ‖q.1‖^2 * ‖q.2.2‖^2)
      ((continuousOn_fst.norm.pow 2).mul (continuousOn_snd.snd.norm.pow 2))
      (by intro x _; simp)).2.1
  have hiH : IntegrableOn H S μ :=
    (hlim (fun q : Jet => q.2.1^2 * ‖q.1‖^2 * gapBaseCurvature S q.1^2)
      (((continuousOn_snd.fst.pow 2).mul (continuousOn_fst.norm.pow 2)).mul
        (((continuousOn_gapBaseCurvature hs).comp continuousOn_fst
          (show MapsTo (fun q : Jet => q.1) (S ×ˢ univ) S from fun _ h => h.1)).pow 2))
      (by intro x _; simp)).2.1
  have hS := measurableSet_gap_surface hs
  have hV : (∫ x in S, V x ∂μ) ≤ θ^2 := by
    have hu := integral_mono_ae hiV (hiM.const_mul (θ^2)) (by
      filter_upwards [ae_restrict_mem hS] with x hx
      by_cases hz : f x = 0
      · simp [V,hz]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hr x hx hz) 2)
        (sq_nonneg _))
    rwa [integral_const_mul,hm,mul_one] at hu
  have hH : (∫ x in S, H x ∂μ) = ∫ x in S, gapBaseCurvature S x^2 * f x^2 ∂σ := by
    rw [(full_turn_radial_change hS H).2]
    refine setIntegral_congr_fun hS fun x hx => ?_
    have hne := norm_ne_zero_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
    unfold H
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    field_simp
  have hG : (∫ x in S, G x ∂μ) + (∫ x in S, V x ∂μ) =
      ∫ x in S, ‖gapBaseGradient S f x‖^2 + f x^2 ∂σ := by
    rw [← integral_add hiG hiV,(full_turn_radial_change hS _).2]
    refine setIntegral_congr_fun hS fun x hx => ?_
    have hne := norm_ne_zero_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
    unfold G V
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two,← mul_add,
      ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hne),one_mul]
  rw [← hH,← hG] at hw
  exact ⟨hiG,hiH,hw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hV) hC.le)⟩

end RemovableSingularityLean.StableRemoval
