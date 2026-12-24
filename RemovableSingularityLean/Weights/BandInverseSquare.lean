/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDensity
public import RemovableSingularityLean.Weights.BandLogLip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverse square bound from the preceding moment

§6. Drop the interpolating factor only
where the relative radius and the next threshold are at most one.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}
variable {z : E3}
variable {η : ℝ} {φ : ℝ → ℝ}
variable {K : ℝ}

theorem band_inverse_square (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hη : 0 < η)
    (hL : 0 ≤ δ (i+1)*M)
    (hw : ∀ x ∈ countDomain S M δ i, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ i) W)
    (hint : IntegrableOn (bandMomentDensity S W φ η M δ i) (countInterior S M δ i) radialMeasure)
    (hk : (∫ x in countInterior S M δ i, bandMomentDensity S W φ η M δ i x ∂radialMeasure) ≤ K) :
    let V := countInterior S M δ i
    let g := fun x => W x * relativeCurvatureRadius S x ^ (-2 : ℝ)
    IntegrableOn g V radialMeasure ∧ (∫ x in V, g x ∂radialMeasure) ≤ K ∧
      (∫⁻ x in V, E (g x) ∂radialMeasure) ≤ E K := by
  intro V g
  let t := bandCutoff (δ (i+1)*M) / 1000
  have ht : 0 < t := div_pos (exp_pos _) (by norm_num)
  have ht' : t ≤ 1 := by
    have hh : bandCutoff (δ (i+1)*M) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hL)
    unfold t
    linarith only [hh]
  have hv := band_interior_measurable hs hp M δ i
  have hb (x) (hx : x ∈ V) : 0 ≤ g x ∧ g x ≤ bandMomentDensity S W φ η M δ i x := by
    have hx' := band_interior_subset hs hp hx
    have hn : 0 < ‖x‖ := hx'.1.2.1
    have hd : 0 < relativeCurvatureRadius S x := div_pos (cappedRadius_pos hs (by positivity) hx'.1.1) hn
    have hd' : relativeCurvatureRadius S x ≤ 1 := (div_le_iff₀ hn).mpr
      ((cappedRadius_le_cap (by positivity : 0 ≤ ‖x‖ / 100) S x).trans (by linarith only [hn]))
    have hg : 0 ≤ g x := mul_nonneg (hw x hx').le (rpow_nonneg hd.le _)
    exact ⟨hg,le_mul_of_one_le_right hg
      ((one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (by linarith only [hη] : -(η/2) ≤ 0)).trans
        (band_psi_bounds hc hmon hl hr hη ht hd hd' ht').1)⟩
  have hwc : ContinuousOn W V := by
    intro x hx
    have hu := band_interior_subset hs hp hx
    exact (band_regular_within hs hu.1.1 hu.1.2.1 hreg hu).continuousWithinAt.mono
      (fun _ hz => hz.1.1)
  have hd : AEMeasurable (relativeCurvatureRadius S) (radialMeasure.restrict V) :=
    ((initial_radius_continuous hs hp).mono (show V ⊆ S from fun _ hz => hz.1.1)).aemeasurable hv
  have hg : IntegrableOn g V radialMeasure := by
    refine hint.mono' ((hwc.aemeasurable hv).mul (hd.pow_const (-2 : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hv] with x hx
    rw [Real.norm_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  refine ⟨hg,(setIntegral_mono_on hg hint hv (fun x hx => (hb x hx).2)).trans hk,?_⟩
  have hnn : 0 ≤ᵐ[radialMeasure.restrict V] bandMomentDensity S W φ η M δ i := by
    filter_upwards [ae_restrict_mem hv] with x hx
    exact (hb x hx).1.trans (hb x hx).2
  have hcost := ENNReal.ofReal_le_ofReal hk
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn] at hcost
  refine (lintegral_mono_ae ?_).trans hcost
  filter_upwards [ae_restrict_mem hv] with x hx
  exact ENNReal.ofReal_le_ofReal (hb x hx).2

end RemovableSingularityLean.Weights
