/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interior moments from the second cutoff measure

§6 and §7. The positive cutoff at each
fixed step gives integrability without a uniform bound. On the
interior the cutoff is one and both powers use the same weight.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Metric MeasureTheory OneSidedCurvature LocalGeometry
open scoped ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {S : Set E3} {δ : ℕ → ℝ} {M η : ℝ} {i : ℕ}
  {W χ : E3 → ℝ} {φ : ℝ → ℝ}

theorem band_moment_cutoff (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η) (hi : 0 < i)
    (hL : 0 ≤ δ (i+1) * M)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hiw : IntegrableOn W (countCore S M δ i) radialMeasure)
    (hχ : ContinuousOn χ (countCore S M δ i))
    (hχ' : ∀ x ∈ countCore S M δ i, χ x ^ 2 ≤ 1)
    (hone : ∀ x ∈ countInterior S M δ i, χ x = 1) :
    let U := countCore S M δ i
    let V := countInterior S M δ i
    let f := bandMomentDensity S W φ η M δ i
    let g := fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η/2))
    IntegrableOn (fun x => χ x ^ 2 * f x) U radialMeasure ∧
      IntegrableOn f V radialMeasure ∧
      (∫ x in V, f x ∂radialMeasure) ≤ (∫ x in U, χ x ^ 2 * f x ∂radialMeasure) ∧
      IntegrableOn g V radialMeasure ∧
      (∫ x in V, g x ∂radialMeasure) ≤ (∫ x in V, f x ∂radialMeasure) := by
  intro U V f g
  let d := relativeCurvatureRadius S
  let t := bandCutoff (δ (i+1) * M) / 1000
  let r := bandCutoff (δ i * M)
  have ht : 0 < t := div_pos (exp_pos _) (by norm_num)
  have ht' : t ≤ 1 := by
    have hu : bandCutoff (δ (i+1) * M) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hL)
    unfold t
    linarith only [hu]
  have hr' : 0 < r := exp_pos _
  have hu : MeasurableSet U := count_core_measurable hs hp M δ i
  have hv : MeasurableSet V := band_interior_measurable hs hp M δ i
  have hsub : V ⊆ U := by
    intro x hx
    refine ⟨(band_interior_subset hs hp hx).1,Or.inr ?_⟩
    have hcut : 2*r < d x := hx.2.resolve_left hi.ne'
    change r < d x
    linarith only [hr',hcut]
  have hd (x) (hx : x ∈ U) : 0 < d x := hr'.trans (hx.2.resolve_left hi.ne')
  have hw' (x) (hx : x ∈ U) := (hw x (count_core_subset S M δ i hx)).le
  have hb (x) (hx : x ∈ U) : 0 ≤ g x ∧ g x ≤ f x ∧ f x ≤ W x * r ^ (-(2+η)) := by
    have hn : 0 < ‖x‖ := hx.1.2.1
    have hd' : d x ≤ 1 := (div_le_iff₀ hn).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hn]))
    have hψ := band_psi_bounds hc hmon hl hr hη ht (hd x hx) hd' ht'
    have hnn := mul_nonneg (hw' x hx) (rpow_nonneg (hd x hx).le (-2))
    refine ⟨mul_nonneg (hw' x hx) (rpow_nonneg (hd x hx).le _),?_,?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hψ.1 hnn)
      change W x * d x ^ (-(2 + η/2)) ≤ _
      rw [mul_assoc, ← rpow_add (hd x hx), neg_add]
    · refine (mul_le_mul_of_nonneg_left hψ.2 hnn).trans ?_
      rw [mul_assoc, ← rpow_add (hd x hx), neg_add]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr'
        (hx.2.resolve_left hi.ne').le (by linarith only [hη])) (hw' x hx)
  have hdc : ContinuousOn d U := (initial_radius_continuous hs hp).mono (fun _ hx => hx.1.1)
  have hψc : ContinuousOn (fun x => bandPsi φ η t (d x)) U :=
    (band_psi_smooth hc η t).continuousOn.comp hdc hd
  have hf : AEMeasurable f (radialMeasure.restrict U) :=
    (hiw.aemeasurable.mul ((hdc.aemeasurable hu).pow_const (-2 : ℝ))).mul (hψc.aemeasurable hu)
  have hnn (x) (hx : x ∈ U) : 0 ≤ f x := (hb x hx).1.trans (hb x hx).2.1
  have hpos : 0 ≤ᵐ[radialMeasure.restrict U] fun x => χ x ^ 2 * f x := by
    filter_upwards [ae_restrict_mem hu] with x hx
    exact mul_nonneg (sq_nonneg _) (hnn x hx)
  have hiχ : IntegrableOn (fun x => χ x ^ 2 * f x) U radialMeasure := by
    refine (hiw.mul_const (r ^ (-(2+η)))).mono'
      (((hχ.pow 2).aemeasurable hu).mul hf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hu,hpos] with x hx hx'
    rw [Real.norm_of_nonneg hx']
    exact (mul_le_of_le_one_left (hnn x hx) (hχ' x hx)).trans (hb x hx).2.2
  have he : (fun x => χ x ^ 2 * f x) =ᵐ[radialMeasure.restrict V] f := by
    filter_upwards [ae_restrict_mem hv] with x hx
    rw [hone x hx, one_pow, one_mul]
  have hif : IntegrableOn f V radialMeasure := (hiχ.mono_set hsub).congr he
  have hig : IntegrableOn g V radialMeasure := by
    refine hif.mono' (((hiw.mono_set hsub).aemeasurable.mul
      (((hdc.mono hsub).aemeasurable hv).pow_const (-(2 + η/2)))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hv] with x hx
    rw [Real.norm_of_nonneg (hb x (hsub hx)).1]
    exact (hb x (hsub hx)).2.1
  refine ⟨hiχ,hif,?_,hig,setIntegral_mono_on hig hif hv (fun x hx => (hb x (hsub hx)).2.1)⟩
  rw [← integral_congr_ae he]
  exact setIntegral_mono_set hiχ hpos (Filter.Eventually.of_forall fun _ h => hsub h)

end RemovableSingularityLean.Weights
