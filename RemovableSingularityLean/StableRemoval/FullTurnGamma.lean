/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnTilt
import RemovableSingularityLean.OneSidedCurvature.TubeAffPatchJet
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Removing the speed factor in the angular integral

§7. The tangent at a critical point of the
distance may be chosen measurably. The bound for the error depends
on the value bound of the covector on the sphere and the coefficient
of the energy estimate. No control of the derivative of the frame is used.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology MeasureTheory Metric LocalGeometry OneSidedCurvature
open RemovalCriteria Weights
open scoped RealInnerProductSpace

variable {S U : Set E3} {N v : E3 → E3} {f : E3 → ℝ} {C θ B : ℝ}
local notation "Cov" => E3 →L[ℝ] ℝ

/-- Continuity of the shape operator for the prescribed normal on the surface. -/
theorem full_turn_shape_continuous (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x)) : ContinuousOn (svShape S N) S := by
  have hcov := sv_cover hs isOpen_univ (hc.mono inter_subset_left) (fun y hy => hn y hy.1)
  rw [inter_univ] at hcov
  intro y hy
  obtain ⟨p,hp⟩ := hcov y hy
  obtain ⟨x,hx,rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,hp⟩
  have hd : ContinuousAt (svShape S N ∘ p.X) (p.Q (p.X x)) := by
    rw [p.hinv x (ball_subset_closedBall hx)]
    exact (tube_aff_patch_shape p).continuousAt (isOpen_ball.mem_nhds hx)
  refine (hd.comp p.hQ.continuous.continuousAt).continuousWithinAt
    |>.congr_of_eventuallyEq_of_mem ?_ hy
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (p.ho.mem_nhds hp)]
    with z hz hz'
  obtain ⟨w,hw,rfl⟩ := show z ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hz,hz'⟩
  simp only [Function.comp_apply, p.hinv w (ball_subset_closedBall hw)]

private theorem full_turn_gamma_sq (h : ℝ) :
    (1 - Real.sqrt (1 - h ^ 2)) ^ 2 ≤ h ^ 2 := by
  rcases le_total (1 - h ^ 2) 0 with he | he
  · rw [Real.sqrt_eq_zero_of_nonpos he]
    linarith only [he]
  have hle : Real.sqrt (1 - h ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  linarith only [Real.sq_sqrt he,
    mul_le_of_le_one_left (Real.sqrt_nonneg (1 - h ^ 2)) hle]

private theorem full_turn_scaled_young {a r κ q : ℝ} (ha : |a| ≤ B * (r * κ))
    (hB : 0 ≤ B) (hq : 0 ≤ q) (g z s : ℝ) :
    2 * q * (|s| * |z ^ 2 * a|) ≤
      B * (q ^ 2 * (z ^ 2 * s ^ 2) + (r ^ 2 * g ^ 2 + z ^ 2 * r ^ 2 * κ ^ 2)) := by
  have hab : |z ^ 2 * a| ≤ z ^ 2 * (B * (r * κ)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  have hy : 2 * (q * |s|) * (r * κ) ≤ q ^ 2 * s ^ 2 + r ^ 2 * κ ^ 2 := by
    have h := sq_nonneg (q * |s| - r * κ)
    rw [sub_sq, mul_pow, sq_abs] at h
    linarith only [h]
  calc
    _ ≤ 2 * q * (|s| * (z ^ 2 * (B * (r * κ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (abs_nonneg _)) (by positivity)
    _ = B * z ^ 2 * (2 * (q * |s|) * (r * κ)) := by ring
    _ ≤ B * z ^ 2 * (q ^ 2 * s ^ 2 + r ^ 2 * κ ^ 2) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ B * (r ^ 2 * g ^ 2) by positivity]

private theorem full_turn_gamma_scalar {L H E : ℝ} (hθ : 0 < θ) (hB : 0 ≤ B)
    (ht : θ * H ≤ E + θ ^ 2 * 1) (he : E ≤ C * θ ^ 2)
    (h : 2 * Real.sqrt θ * L ≤ B * (θ * H + E)) :
    L ≤ B * (1 + 2 * C) / 2 * θ * Real.sqrt θ := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt θ by positivity)
  calc
    _ ≤ B * (θ * H + E) := h
    _ ≤ B * ((1 + 2 * C) * θ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht,he]) hB
    _ = B * (1 + 2 * C) * θ * Real.sqrt θ ^ 2 := by rw [Real.sq_sqrt hθ.le]; ring
    _ = _ := by ring

/-- The angular densities with and without the speed factor are integrable.
Their absolute difference costs at most a fixed multiple of θ √θ. -/
theorem full_turn_gamma (hs : embedded_surface S) (hp : proper_in S U)
    (ho : IsOpen U) (h₀ : (0 : E3) ∉ U) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hl : ∃ K, LipschitzOnWith K f S) (hk : HasCompactSupport (S.domRestrict f))
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hm : (∫ x in S, f x ^ 2 ∂radialMeasure) = 1)
    (he : (∫ x in S, ‖x‖ ^ 2 * ‖gapBaseGradient S f x‖ ^ 2 +
      f x ^ 2 * ‖x‖ ^ 2 * gapBaseCurvature S x ^ 2 ∂radialMeasure) ≤ C * θ ^ 2)
    (hv : AEStronglyMeasurable v (radialMeasure.restrict S))
    (ht : ∀ x ∈ S, ‖v x‖ = 1 ∧ ⟪N x,v x⟫ = 0)
    {β : E3 → Cov} (hβ : ContinuousOn β (sphere 0 1)) (hB : 0 ≤ B)
    (hb : ∀ n : E3, ‖n‖ = 1 → ‖β n‖ ≤ B) :
    let γ := fun x => Real.sqrt (1 - (⟪x,N x⟫ / ‖x‖) ^ 2)
    let I := fun x => f x ^ 2 * β (N x) (‖x‖ • svShape S N x (v x))
    let J := fun x => γ x * I x
    IntegrableOn I S radialMeasure ∧ IntegrableOn J S radialMeasure ∧
      (∫ x in S, |I x - J x| ∂radialMeasure) ≤ B * (1 + 2 * C) / 2 * θ * Real.sqrt θ ∧
      |(∫ x in S, I x ∂radialMeasure) - (∫ x in S, J x ∂radialMeasure)| ≤
        B * (1 + 2 * C) / 2 * θ * Real.sqrt θ := by
  intro γ I J
  obtain ⟨hiM,hiH,hiE,htilt⟩ := full_turn_tilt hs hp ho h₀ hc hn hl hk hθ.le hθ'
  rw [hm] at htilt
  have hS := measurableSet_gap_surface hs
  have hA := full_turn_shape_continuous hs hc hn
  have hβN : ContinuousOn (β ∘ N) S :=
    hβ.comp hc (fun x hx => mem_sphere_zero_iff_norm.mpr (hn x hx).1)
  have happ : Continuous (fun p : Cov × (ℝ × ((E3 →L[ℝ] E3) × E3)) =>
      p.1 (p.2.1 • p.2.2.1 p.2.2.2)) :=
    continuous_fst.clm_apply (continuous_snd.fst.smul
      (continuous_snd.snd.fst.clm_apply continuous_snd.snd.snd))
  have hi : AEStronglyMeasurable I (radialMeasure.restrict S) :=
    hiM.aestronglyMeasurable.mul (happ.comp_aestronglyMeasurable
      ((hβN.aestronglyMeasurable hS).prodMk (continuous_norm.aestronglyMeasurable.prodMk
        ((hA.aestronglyMeasurable hS).prodMk hv))))
  have hγ : ContinuousOn γ S := by
    have hne (x) (hx : x ∈ S) : ‖x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (fun h => h₀ (h ▸ hp.1 hx))
    exact (continuousOn_const.sub (((continuousOn_id.inner (𝕜 := ℝ) hc).div
      continuous_norm.continuousOn hne).pow 2)).sqrt
  have hval (x) (hx : x ∈ S) :
      |β (N x) (‖x‖ • svShape S N x (v x))| ≤ B * (‖x‖ * gapBaseCurvature S x) := by
    rw [← Real.norm_eq_abs]
    refine ((β (N x)).le_of_opNorm_le (hb _ (hn x hx).1) _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (full_turn_normal_bound hs hx hc hn (ht x hx).1 (ht x hx).2) (norm_nonneg _)) hB
  have hI : IntegrableOn I S radialMeasure := by
    refine ((hiM.add hiE).const_mul B).mono' hi ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    have h := full_turn_scaled_young (hval x hx) hB zero_le_one
      ‖gapBaseGradient S f x‖ (f x) 1
    simp only [one_pow, abs_one, one_mul, mul_one] at h
    rw [Real.norm_eq_abs]
    exact (show |I x| ≤ 2 * |I x| by linarith only [abs_nonneg (I x)]).trans h
  have hJ : IntegrableOn J S radialMeasure := by
    refine Integrable.mono hI ((hγ.aestronglyMeasurable hS).mul hi) ?_
    filter_upwards [ae_restrict_mem hS] with x _
    unfold J
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ γ x from Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
  have hcost := integral_mono_ae ((hI.sub hJ).norm.const_mul (2 * Real.sqrt θ))
    (((hiH.const_mul θ).add hiE).const_mul B) (by
      filter_upwards [ae_restrict_mem hS] with x hx
      have h := full_turn_scaled_young (hval x hx) hB (Real.sqrt_nonneg θ)
        ‖gapBaseGradient S f x‖ (f x) (1 - γ x)
      rw [Real.sq_sqrt hθ.le] at h
      rw [Pi.sub_apply, Real.norm_eq_abs, show I x - J x = (1 - γ x) * I x by
        unfold J; ring, abs_mul]
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (full_turn_gamma_sq _) (sq_nonneg _)) hθ.le) _) hB))
  rw [integral_const_mul, integral_const_mul,
    integral_add' (hiH.const_mul θ) hiE, integral_const_mul] at hcost
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hcost
  have h := full_turn_gamma_scalar hθ hB htilt he hcost
  refine ⟨hI,hJ,h,?_⟩
  rw [← integral_sub hI hJ]
  exact abs_integral_le_integral_abs.trans h

end RemovableSingularityLean.StableRemoval
