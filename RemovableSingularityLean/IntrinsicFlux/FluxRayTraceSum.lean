/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Summing the endpoint fluxes over contributing centers

§5. The terminal integrals dominate the angular trace of
f²/s. The positive part of the core flux is bounded by the circle trace,
so the upper estimate needs no lower bound for the core coefficient.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real ENNReal

local notation "Q" => ℝ × ℝ
local notation "E" => ENNReal.ofReal

theorem flux_ray_trace_sum {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {a : E3 → Q → ℝ} {f : E3 → ℝ} {m L : ℝ} (hm : 0 ≤ m) (hL : 0 ≤ L) :
    let Z := fluxContributing S P V d k
    let l := fun p => k * cappedRadius S d p / 20
    let τ := fun p => fluxClosedStop (T p)
    let s := fluxRadius S P d k
    let γ := fun p θ => (A p (l p,θ)).1
    let w := fun p => fluxRayEnd (A p) (a p) f (l p)
    let u := fun p θ => w p (τ p θ,θ)
    let v := fun p θ => w p (l p,θ)
    (∀ p : Z, ∀ θ ∈ Icc (-π) π, m ≤ a p (τ p θ,θ) ∧ a p (l p,θ) ≤ L) →
    (∀ p : Z, IntervalIntegrable (u p) volume (-π) π) →
    (∀ p : Z, IntervalIntegrable (v p) volume (-π) π) →
    (0 ≤ ∑' p : Z, ∫ θ in -π..π, u p θ) ∧
    (E m * fluxTraceSum Z A T (fun x => f x ^ 2 / s x) ≤
      E (∑' p : Z, ∫ θ in -π..π, u p θ)) ∧
    (E (∑' p : Z, ∫ θ in -π..π, v p θ) ≤ E L * ∑' p : Z, fluxCircleTrace s f (γ p)) := by
  intro Z l τ s γ w u v ha hu hv
  have hz : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hz.fintype
  have hs₀ (x) : 0 ≤ s x := ENNReal.toReal_nonneg
  have htrace (p : Z) (θ) (hθ : θ ∈ Ioc (-π) π) :=
    flux_ray_trace hs hproper ho hd hk hsel p.property (a := a p) (f := f) θ hθ
      (ha p θ (Ioc_subset_Icc_self hθ)).1 (ha p θ (Ioc_subset_Icc_self hθ)).2
  have hu₀ (p : Z) : 0 ≤ᵐ[volume.restrict (Ioc (-π) π)] u p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    refine le_trans ?_ (htrace p θ hθ).1
    exact mul_nonneg hm (mul_nonneg (div_nonneg (sq_nonneg _) (hs₀ _)) (norm_nonneg _))
  have hi (p : Z) : 0 ≤ ∫ θ in Ioc (-π) π, u p θ := integral_nonneg_of_ae (hu₀ p)
  simp only [fluxTraceSum,tsum_fintype,intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  refine ⟨Finset.sum_nonneg fun p _ => hi p,?_,?_⟩
  · rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hi p),Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [fluxScalarTrace,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ofReal_integral_eq_lintegral_ofReal (hu p).1 (hu₀ p)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [fluxScalarWeight,← ENNReal.ofReal_mul hm]
    exact ENNReal.ofReal_le_ofReal (htrace p θ hθ).1
  let b := fun (p : Z) θ => max (v p θ) 0
  have hb (p : Z) : 0 ≤ b p := fun _ => le_max_right _ _
  have hb' (p : Z) : 0 ≤ ∫ θ in Ioc (-π) π, b p θ := integral_nonneg (hb p)
  have he : (∑ p : Z, ∫ θ in Ioc (-π) π, v p θ) ≤ ∑ p : Z, ∫ θ in Ioc (-π) π, b p θ :=
    Finset.sum_le_sum fun p _ => integral_mono (hv p).1 (hv p).1.pos_part (fun _ => le_max_left _ _)
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hb' p),Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [fluxCircleTrace,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ofReal_integral_eq_lintegral_ofReal (hv p).1.pos_part (ae_of_all _ (hb p))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [← ENNReal.ofReal_mul hL]
  refine ENNReal.ofReal_le_ofReal (max_le (htrace p θ hθ).2 ?_)
  exact mul_nonneg hL (mul_nonneg (sq_nonneg _) (div_nonneg (norm_nonneg _) (hs₀ _)))

end RemovableSingularityLean.IntrinsicFlux
