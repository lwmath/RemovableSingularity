/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnPoint
public import RemovableSingularityLean.StableRemoval.FullTurnLimit
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.JOTangent
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.RemovalCriteria.GrowthRadialIBP
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# The first estimate in the full turn lemma

§7. Test the radial divergence on the
oriented surface, keeping the sign of the curvature term. Pass the
resulting estimate to a compact Lipschitz test before using the mass
and energy bounds. The higher moment is only needed later.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open IntrinsicFlux Weights
open scoped RealInnerProductSpace ContDiff

variable {S U : Set E3} {N : E3 → E3} {f : E3 → ℝ} {C θ : ℝ}

/-- The compact smooth test of the radial divergence in radial area. -/
theorem full_turn_smooth_ibp (hs : embedded_surface S) (hp : proper_in S U)
    (h₀ : (0 : E3) ∉ U) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    {e : E3 → Fin 2 → E3} (he : ∀ x ∈ S, Orthonormal ℝ (e x) ∧ ∀ i, ⟪N x,e x i⟫ = 0)
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (ht : tsupport f ⊆ U) :
    let D := fun x => 2 * f x * ⟪x,gapBaseGradient S f x⟫ + f x ^ 2 *
      (2 * (⟪x,N x⟫ / ‖x‖) ^ 2 - (∑ i, ⟪e x i,svShape S N x (e x i)⟫) * ⟪x,N x⟫)
    IntegrableOn D S radialMeasure ∧ (∫ x in S, D x ∂radialMeasure) = 0 := by
  intro D
  let u := fun x => ‖x‖ ^ (-2 : ℝ) * f x ^ 2
  have hm := measurableSet_gap_surface hs
  have hcov : ∀ y ∈ S, ∃ p : SVPatch S N, y ∈ p.O := by
    have h := sv_cover hs isOpen_univ (hc.mono inter_subset_left) (fun y hy => hn y hy.1)
    rw [inter_univ] at h
    exact h
  have hu : ContDiff ℝ 1 u := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport f
    · have hne : x ≠ 0 := fun h => h₀ (h ▸ ht hx)
      exact ((contDiffAt_norm ℝ hne).rpow_const_of_ne (norm_ne_zero_iff.mpr hne)).mul
        (hf.contDiffAt.pow 2)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    simp [u,image_eq_zero_of_notMem_tsupport hy]
  have hsub : tsupport u ⊆ tsupport f := by
    refine closure_mono fun x hx h => hx ?_
    simp [u,h]
  obtain ⟨hi,hz⟩ := growth_radial_ibp hm hcov he (hp.isCompact_inter hk ht)
    inter_subset_left hu (inter_subset_inter_right S hsub)
  have hident : EqOn (fun x => ⟪x,svProj (N x) (gradient u x)⟫ +
      u x * (2 - (∑ i, ⟪e x i,svShape S N x (e x i)⟫) * ⟪x,N x⟫))
      (fun x => ‖x‖ ^ (-2 : ℝ) * D x) S := by
    intro x hx
    obtain ⟨g,hg,hng⟩ := flux_normal_chart hs hx (hc x hx)
      (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
    have hgrad : gapBaseGradient S f x = svProj (N x) (gradient f x) := by
      rw [higher_gradient_local hs hx hg (hf.differentiable one_ne_zero x),
        hng.self_of_nhdsWithin hx]
      rfl
    have hne : x ≠ 0 := fun h => h₀ (h ▸ hp.1 hx)
    dsimp only [D]
    rw [hgrad]
    exact full_turn_divergence hne hf _ _
  rw [(full_turn_radial_change hm D).1, (full_turn_radial_change hm D).2,
    ← setIntegral_congr_fun hm hident]
  exact ⟨hi.congr_fun hident hm,hz⟩

private theorem full_turn_smooth_tilt (hs : embedded_surface S) (hp : proper_in S U)
    (h₀ : (0 : E3) ∉ U) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (ht : tsupport f ⊆ U)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let M := fun x => f x ^ 2
    let H := fun x => f x ^ 2 * (⟪x,N x⟫ / ‖x‖) ^ 2
    let E := fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S f x‖ ^ 2 +
      f x ^ 2 * ‖x‖ ^ 2 * gapBaseCurvature S x ^ 2
    IntegrableOn M S radialMeasure → IntegrableOn H S radialMeasure →
      IntegrableOn E S radialMeasure →
      θ * (∫ x in S, H x ∂radialMeasure) ≤
        (∫ x in S, E x ∂radialMeasure) + θ ^ 2 * (∫ x in S, M x ∂radialMeasure) := by
  intro M H E hiM hiH hiE
  classical
  choose! e he ht' using fun x hx => jo_patch_frame (hn x hx).1
  obtain ⟨hiD,hz⟩ := full_turn_smooth_ibp hs hp h₀ hc hn
    (e := e) (fun x hx => ⟨he x hx, ht' x hx⟩) hf hk ht
  have h := integral_mono_ae (hiH.const_mul θ)
    (((hiD.const_mul θ).add hiE).add (hiM.const_mul (θ ^ 2))) (by
      filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs)] with x hx
      have hne : x ≠ 0 := fun h => h₀ (h ▸ hp.1 hx)
      exact full_turn_point hne (full_turn_trace_bound hs hx hc hn (he x hx) (ht' x hx))
        hθ hθ' _ _ _)
  rw [integral_const_mul, integral_add' ((hiD.const_mul θ).add hiE) (hiM.const_mul _),
    integral_add' (hiD.const_mul θ) hiE, integral_const_mul, hz, mul_zero, zero_add,
    integral_const_mul] at h
  exact h

/-- The tilt estimate before normalization. The surface may have infinite
area, and the same continuous unit normal is used throughout. -/
theorem full_turn_tilt (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (h₀ : (0 : E3) ∉ U) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ B, LipschitzOnWith B f S) (hk : HasCompactSupport (S.domRestrict f))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let M := fun x => f x ^ 2
    let H := fun x => f x ^ 2 * (⟪x,N x⟫ / ‖x‖) ^ 2
    let E := fun x => ‖x‖ ^ 2 * ‖gapBaseGradient S f x‖ ^ 2 +
      f x ^ 2 * ‖x‖ ^ 2 * gapBaseCurvature S x ^ 2
    IntegrableOn M S radialMeasure ∧ IntegrableOn H S radialMeasure ∧
      IntegrableOn E S radialMeasure ∧
      θ * (∫ x in S, H x ∂radialMeasure) ≤
        (∫ x in S, E x ∂radialMeasure) + θ ^ 2 * (∫ x in S, M x ∂radialMeasure) := by
  intro M H E
  obtain ⟨v,hv,hlim⟩ := full_turn_lip_approx hs ho hp.1 h₀ hl hk
  let A := S ×ˢ (univ : Set (ℝ × E3))
  have hx : ContinuousOn Prod.fst A := continuous_fst.continuousOn
  have hz : ContinuousOn (fun p => p.2.1 ^ 2) A := continuous_snd.fst.continuousOn.pow 2
  have hr := hx.norm.pow 2
  have hN := hc.comp hx (fun _ hp => hp.1)
  have hκ := (continuousOn_gapBaseCurvature hs).comp hx (fun _ hp => hp.1)
  obtain ⟨hm,hiM,htM⟩ := hlim (fun p => p.2.1 ^ 2) hz (fun _ _ => by simp)
  obtain ⟨hh,hiH,htH⟩ := hlim (fun p => p.2.1 ^ 2 * (⟪p.1,N p.1⟫ / ‖p.1‖) ^ 2)
    (hz.mul (((hx.inner (𝕜 := ℝ) hN).div hx.norm (fun p h =>
      norm_ne_zero_iff.mpr (fun he => h₀ (he ▸ hp.1 h.1)))).pow 2)) (fun _ _ => by simp)
  obtain ⟨he,hiE,htE⟩ := hlim (fun p => ‖p.1‖ ^ 2 * ‖p.2.2‖ ^ 2 +
      p.2.1 ^ 2 * ‖p.1‖ ^ 2 * gapBaseCurvature S p.1 ^ 2)
    ((hr.mul (continuous_snd.snd.continuousOn.norm.pow 2)).add
      ((hz.mul hr).mul (hκ.pow 2))) (fun _ _ => by simp)
  refine ⟨hiM,hiH,hiE,le_of_tendsto_of_tendsto' (htH.const_mul θ)
    (htE.add (htM.const_mul (θ ^ 2))) ?_⟩
  intro n
  exact full_turn_smooth_tilt hs hp h₀ hc hn (hv n).1 (hv n).2.1 (hv n).2.2
    hθ hθ' (hm n) (hh n) (he n)

/-- §7. A normalized Lipschitz test of energy
at most C θ² has squared tilt integral at most (1 + C) θ. -/
theorem full_turn_tilt_normalized (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (h₀ : (0 : E3) ∉ U) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ B, LipschitzOnWith B f S) (hk : HasCompactSupport (S.domRestrict f))
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hm : (∫ x in S, f x ^ 2 ∂radialMeasure) = 1)
    (he : (∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S f x‖ ^ 2 +
      f x ^ 2 * ‖x‖ ^ 2 * gapBaseCurvature S x ^ 2 ∂radialMeasure) ≤ C * θ ^ 2) :
    (∫ x in S, f x ^ 2 * (⟪x,N x⟫ / ‖x‖) ^ 2 ∂radialMeasure) ≤ (1 + C) * θ := by
  have h := (full_turn_tilt hs hp ho h₀ hc hn hl hk hθ.le hθ').2.2.2
  rw [hm] at h
  apply le_of_mul_le_mul_left _ hθ
  linarith only [h,he]

end RemovableSingularityLean.StableRemoval
