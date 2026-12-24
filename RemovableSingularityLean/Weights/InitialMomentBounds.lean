/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialEnlarge
public import RemovableSingularityLean.Weights.InitialTransfer
public import RemovableSingularityLean.Weights.InitialPadded
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith

/-!
# Inverse moment on the band and on the ends

§6. On the enlarged ends the lower bound for
the distance to the middle loses at most four. The exponential
estimate therefore loses only a fixed factor.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "E" => ENNReal.ofReal

open LocalGeometry

theorem initial_moment_bounds {S : Set E3} {α ε M C ρ b : ℝ} (hs : embedded_surface S)
    (ha : α ∈ Icc (0:ℝ) 1) (he : ε ∈ Icc (0:ℝ) 1)
    (f : E3 → ℝ≥0∞)
    (hsmall : ∀ x ∈ initialBand M b, 0 < ‖x‖ ∧ ‖x‖ ≤ 1 ∧ ‖x‖ ≤ ρ)
    (h : ∀ j, growthRadius j / 2 ≤ ρ →
      (∫⁻ x in S ∩ growthAnnulus j, f x ∂μ) ≤ E C * μ (S ∩ initialWide j))
    (hpos : 0 < initialMass S α ε M)
    (hmass : (∫⁻ x in S ∩ initialBand M (b + 4), E (initialWeight S α ε M x)
      ∂radialMeasure) ≤ 2)
    (ht : ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M (b + 4) →
      IntegrableOn (initialWeight S α ε M) (S ∩ A) radialMeasure ∧
        ∀ d : ℝ, (∀ x ∈ A, d ≤ |logRadius x - M|) →
          (∫ x in S ∩ A, initialWeight S α ε M x ∂radialMeasure) ≤ exp (ε * M / 20 - ε * d)) :
    let K := E (exp 10) * E C * E (exp 10) * 4
    let g := fun x => E (initialWeight S α ε M x) * f x
    (∫⁻ x in S ∩ initialBand M b, g x ∂radialMeasure) ≤ K * 2 ∧
    ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
      (∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
      (∫⁻ x in S ∩ A, g x ∂radialMeasure) ≤ K * E (exp 4) * E (exp (-ε * M / 5)) := by
  intro K g
  have hm := measurableSet_gap_surface hs
  have hb := initial_band_measurable M (b + 4)
  constructor
  · refine (initial_transfer hm (initial_band_measurable M b) hb ha he M f hsmall
      (fun _ hx => hx.1) ?_ h).trans (mul_le_mul_right hmass K)
    rintro j ⟨x,hx,hj⟩ y hy
    exact (initial_enlarge hx hj hy).1
  intro A hA hsub hend
  let B := initialBand M (b + 4) ∩ {y | M / 4 - 4 ≤ |logRadius y - M|}
  have hB : MeasurableSet B := by
    have hl : Measurable logRadius := measurable_norm.log.neg
    exact hb.inter (measurableSet_le measurable_const (continuous_abs.measurable.comp (hl.sub_const M)))
  have hwide : ∀ j, (A ∩ growthAnnulus j).Nonempty → initialWide j ⊆ B := by
    rintro j ⟨x,hx,hj⟩ y hy
    obtain ⟨hy',hd⟩ := initial_enlarge (hsub hx) hj hy
    exact ⟨hy',by change M / 4 - 4 ≤ |logRadius y - M|; linarith only [hd,hend x hx]⟩
  obtain ⟨hi,hD⟩ := ht B hB inter_subset_left
  have hn (x : E3) : 0 ≤ initialWeight S α ε M x :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (rpow_nonneg (norm_nonneg _) _)) (exp_pos _).le
  refine (initial_transfer hm hA hB ha he M f (fun x hx => hsmall x (hsub hx))
    (fun _ hx => hx.1.1) hwide h).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),mul_assoc K,
    ← ENNReal.ofReal_mul (exp_pos 4).le,← exp_add]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ((hD (M/4-4) (fun _ hx => hx.2)).trans
    (exp_le_exp.mpr ?_))) K
  linarith only [he.2]

end RemovableSingularityLean.Weights
