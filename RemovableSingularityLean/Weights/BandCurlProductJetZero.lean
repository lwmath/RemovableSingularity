/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlMeeting
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Uniqueness of the tangential derivative from rotated tests

§7. The test coefficient equals one locally, so the scalar
integrand is locally integrable. Testing in the three coordinate
directions gives a single exceptional set for all tangent vectors.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3

theorem band_curl_product_jet_zero {S O : Set E3} {N G : E3 → E3}
    (hs : MeasurableSet S) (ho : IsOpen O) (hn : ∀ x ∈ S, ‖N x‖ = 1)
    (h : ∀ (v : E3) (φ : E3 → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ O →
      let f := fun x => φ x * bandCurlPair (N x) v (G x)
      IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) = 0) :
    ∀ᵐ x ∂(μ).restrict (S ∩ O), ∀ e : E3, ⟪N x,e⟫ = 0 → ⟪G x,e⟫ = 0 := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have hz (v : E3) : ∀ᵐ x ∂(μ).restrict S, x ∈ O → bandCurlPair (N x) v (G x) = 0 := by
    let f := fun x => bandCurlPair (N x) v (G x)
    have hi : LocallyIntegrableOn f O ((μ).restrict S) := by
      intro x hx
      obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
      let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
      have hb := (h v b b.contDiff b.hasCompactSupport (b.tsupport_eq ▸ ht)).1
      refine ⟨closedBall x b.rIn,mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds _ b.rIn_pos),hb.integrableOn.congr_fun ?_ measurableSet_closedBall⟩
      intro y hy
      simp only [f,b.one_of_mem_closedBall hy,one_mul]
    exact ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi fun φ hc hk ht =>
      (h v φ (hc.of_le (by simp)) hk ht).2
  rw [inter_comm,← Measure.restrict_restrict ho.measurableSet,ae_restrict_iff' ho.measurableSet]
  filter_upwards [ae_restrict_mem hs,ae_all_iff.mpr (fun i => hz (B i))] with x hx hB
  intro hx' e he
  have hall (v : E3) : bandCurlPair (N x) v (G x) = 0 := by
    have hu := congrArg (fun z => bandCurlPair (N x) z (G x)) (B.sum_repr v)
    simp only [map_sum,sum_apply,map_smul,smul_apply,fun i => hB i hx',smul_zero,
      Finset.sum_const_zero] at hu
    exact hu.symm
  have ht := hall (tubeCross (N x) e)
  rw [band_curl_pair,tubeCross_cross,he,zero_smul,real_inner_self_eq_norm_sq,hn _ hx,
    one_pow,one_smul,zero_sub,neg_neg,real_inner_comm] at ht
  exact ht

end RemovableSingularityLean.Weights
