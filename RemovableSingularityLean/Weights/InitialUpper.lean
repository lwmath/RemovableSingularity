/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialWeight
public import RemovableSingularityLean.Weights.InitialIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper bounds for the mass before normalization

§6. Move the power just above the upper rate. Its integral
is fixed while M tends to infinity. The bound is uniform over all
measurable parts of the padded band at distance at least d from M.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem initial_compare {x : E3} {α ε δ d M : ℝ} (hn : 0 < ‖x‖)
    (he : 0 ≤ ε) (hδ : 0 ≤ δ) (hu : logRadius x ≤ 2 * M)
    (hd : d ≤ |logRadius x - M|) :
    initialKernel α ε M x ≤ exp (2 * δ * M - ε * d) * ‖x‖ ^ (α + δ - 2) := by
  have ht := hd.trans (abs_le_sqrt (le_add_of_nonneg_left zero_le_one))
  unfold initialKernel initialProfile
  rw [rpow_def_of_pos hn,rpow_def_of_pos hn,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  unfold logRadius at *
  linarith only [mul_le_mul_of_nonneg_left ht he,mul_le_mul_of_nonneg_left hu hδ]

theorem initial_upper {S : Set E3} {α ε γ : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)))
    (ha : limsup (dyadicRate (growthArea S)) atTop = α) (hα : α < 1)
    (he : 0 ≤ ε) (hγ : 0 < γ) (b : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ (A : Set E3) (d : ℝ), MeasurableSet A →
      A ⊆ initialBand M b → (∀ x ∈ A, d ≤ |logRadius x - M|) →
      IntegrableOn (initialKernel α ε M) (S ∩ A) μ ∧
        (∫ x in S ∩ A, initialKernel α ε M x ∂μ) ≤ exp (γ * M - ε * d) := by
  let δ := min (γ / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have ht : 0 < γ - 2 * δ := by linarith only [min_le_left (γ/4) 1,hγ]
  let V := S ∩ {x : E3 | 0 < ‖x‖ ∧ ‖x‖ ≤ 1 / 2}
  let f := fun x : E3 => ‖x‖ ^ (α + δ - 2)
  have hi : IntegrableOn f V μ := initial_integrable hs hp hb
    (ha.trans_lt (lt_add_of_pos_right _ hδ)) (by linarith only [hα,min_le_right (γ/4) 1])
  have hlim := tendsto_exp_atTop.comp ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop ht)
  filter_upwards [hlim.eventually (eventually_ge_atTop (∫ x in V, f x ∂μ)),
    eventually_ge_atTop (2 * (b + log 2))] with M hM hlarge
  intro A d hm hA hd
  have hsub : S ∩ A ⊆ V := by
    intro x hx
    obtain ⟨hn,hl,_⟩ := hA hx.2
    refine ⟨hx.1,hn,?_⟩
    rw [← exp_log hn,one_div, show (2:ℝ)⁻¹ = exp (-log 2) by rw [exp_neg, exp_log zero_lt_two]]
    apply exp_le_exp.mpr
    unfold logRadius at hl
    linarith only [hl,hlarge]
  let c := exp (2 * δ * M - ε * d)
  have hle : ∀ᵐ x ∂(μ).restrict (S ∩ A), initialKernel α ε M x ≤ c * f x := by
    refine (ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hm)).mono ?_
    intro x hx
    obtain ⟨hn,_,hu⟩ := hA hx
    exact initial_compare hn he hδ.le (by linarith only [hu,hlarge,log_pos one_lt_two]) (hd x hx)
  have hj := (hi.mono_set hsub).const_mul c
  have hk := Integrable.mono_nonneg hj (initial_kernel_measurable α ε M).aestronglyMeasurable
    (.of_forall (initial_kernel_nonneg _ _ _)) hle
  refine ⟨hk,(integral_mono_ae hk hj hle).trans ?_⟩
  rw [integral_const_mul]
  have hv := setIntegral_mono_set hi (.of_forall fun x => rpow_nonneg (norm_nonneg x) _)
    (ae_of_all _ fun _ hx => hsub hx)
  change (∫ x in V, f x ∂μ) ≤ exp ((γ - 2 * δ) * M) at hM
  refine (mul_le_mul_of_nonneg_left (hv.trans hM) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end RemovableSingularityLean.Weights
