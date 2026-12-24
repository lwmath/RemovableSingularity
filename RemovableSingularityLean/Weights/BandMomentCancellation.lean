/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlOrientation
public import RemovableSingularityLean.OneSidedCurvature.HigherDivUnique
import RemovableSingularityLean.OneSidedCurvature.HigherChartTest
import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import RemovableSingularityLean.OneSidedCurvature.HigherTestGlue
import RemovableSingularityLean.LocalGeometry.SVCover
import RemovableSingularityLean.LocalGeometry.SVSmooth
import RemovableSingularityLean.LocalGeometry.SVTransfer
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Jacobian cancellation for the approximating field

§7. The coefficient of the Jacobian in band_moment_div_curl
is constant. On the oriented annulus we can integrate the exterior
product of two scalar components directly. Only the test factor
has to vanish near the boundary.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria Filter Topology
open scoped NNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => ball (0:Plane)
local notation "D" => fderiv ℝ
local notation "μ" => surfaceMeasure E3

private theorem band_moment_cancellation_disk {r : ℝ} {g φ : Plane → ℝ}
    (hg : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 g x)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (ht : tsupport φ ⊆ B r) :
    IntegrableOn (bandCurlWedge φ g) (B r) ∧ (∫ x in B r, bandCurlWedge φ g x) = 0 := by
  by_cases hr : 0 < r
  · obtain ⟨a,⟨ha,har⟩,ht'⟩ := exists_pos_lt_subset_ball hr (isClosed_tsupport _) ht
    have hc : LipschitzOnWith 0 (fun _ : Plane => (1:ℝ)) (closedBall 0 r) :=
      (LipschitzWith.const _).lipschitzOnWith
    have h := (band_curl_wedge ha har hc (ae_of_all _ fun _ => differentiableAt_const _) hg).2
      φ hφ hk ht'
    have hz (y) (hy : y ∉ B a) : bandCurlWedge φ g y = 0 := by
      simp [bandCurlWedge,fderiv_of_notMem_tsupport ℝ (mt (@ht' y) hy)]
    have hi : IntegrableOn (bandCurlWedge φ g) (B a) ∧
        (∫ x in B a, bandCurlWedge φ g x) = 0 := by
      have he : bandCurlWedge (fun _ => 1) g = 0 := by funext x; simp [bandCurlWedge]
      simpa only [he,Pi.zero_apply,mul_zero,zero_add,one_mul] using h
    refine ⟨(hi.1.integrable_of_forall_notMem_eq_zero hz).integrableOn,?_⟩
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_ball har.le) (fun x hx => hz x hx.2)]
    exact hi.2
  rw [ball_eq_empty.mpr (le_of_not_gt hr)]
  exact ⟨integrableOn_empty,setIntegral_empty⟩

private theorem band_moment_cancellation_patch {S : Set E3} {N : E3 → E3}
    {g : E3 → ℝ} (hs : embedded_surface S) (p : SVPatch S N) (hg : ContDiff ℝ 1 g) :
    higherLocalTest S p.O 1 0 0 (bandCurlFlux N (gapBaseGradient S g)) 0 := by
  intro ψ hψ hsup
  obtain ⟨φ,hφ,hk,ht,hφψ⟩ := sv_pull_weight p hψ hsup
  have hc : ContDiff ℝ 1 φ := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases h : x ∈ tsupport φ
    · exact hφ x (ball_subset_closedBall (ht h))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
  let W := bandCurlWedge φ (g ∘ p.X)
  let L := higherTestDensity S 1 0 0 (bandCurlFlux N (gapBaseGradient S g)) 0 ψ
  obtain ⟨hi,hz⟩ := band_moment_cancellation_disk (g := g ∘ p.X)
    (fun x hx => hg.contDiffAt.comp x ((p.hc x hx).of_le (by decide))) hc hk ht
  obtain ⟨σ,hσ,hor⟩ := tube_orientation p.hc p.hi
    (fun x hx => (p.hN x hx).continuousAt.continuousWithinAt) p.hn
    (fun x hx i => p.ht x hx (b i))
  have he (x) (hx : x ∈ B p.r) : joArea p.X x * L (p.X x) = σ * W x := by
    have hm : ∀ᶠ z in 𝓝 x, p.X z ∈ S :=
      (isOpen_ball.eventually_mem hx).mono fun _ hz' => (sv_patch_mem p hz').1
    have hX := (p.hc x (ball_subset_closedBall hx)).differentiableAt (by decide)
    have hφ' : φ =ᶠ[𝓝 x] ψ ∘ p.X :=
      (isOpen_ball.eventually_mem hx).mono fun z hz' => (hφψ z hz').1
    have hw := band_curl_area (hor x (ball_subset_closedBall hx))
      (fun i => higher_chart_deriv hs hX hm (hψ.differentiable one_ne_zero _) hφ' (b i))
      (fun i => higher_chart_deriv hs hX hm (hg.differentiable one_ne_zero _)
        (Filter.EventuallyEq.rfl : g ∘ p.X =ᶠ[𝓝 x] g ∘ p.X) (b i))
    have hσσ : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
    unfold W
    rw [← hw,← mul_assoc,← mul_assoc,hσσ,one_mul,band_curl_pair]
    simp [L,higherTestDensity,bandCurlFlux]
  have hi' : IntegrableOn (fun x => σ*W x) (B p.r) := hi.const_mul σ
  refine sv_area_zero p (measurableSet_gap_surface hs)
    (fun _ _ h => higher_test_vanish (mt (@hsup _) h))
    (hi'.congr_fun (fun x hx => (he x hx).symm) measurableSet_ball) ?_
  rw [setIntegral_congr_fun measurableSet_ball he,integral_const_mul]
  exact mul_eq_zero_of_right _ hz

theorem band_moment_cancellation {S : Set E3} {N : E3 → E3} {g ψ : E3 → ℝ}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hg : ContDiff ℝ 1 g) (hψ : ContDiff ℝ 1 ψ) (hk : IsCompact (S ∩ tsupport ψ)) :
    let J := fun x => bandCurlPair (N x) (gapBaseGradient S g x) (gapBaseGradient S ψ x)
    IntegrableOn J S μ ∧ (∫ x in S, J x ∂μ) = 0 := by
  intro J
  have hcov := sv_cover hs isOpen_univ (N := N) (by simpa using hc) (by simpa using hn)
  rw [inter_univ] at hcov
  have h := higher_glue_test (V := 1) (f := 0) (L := 0)
    (Y := bandCurlFlux N (gapBaseGradient S g)) (η := 0) hs hψ hk (by
      intro x hx
      obtain ⟨p,hp⟩ := hcov x hx.1
      exact ⟨p.O,p.ho,hp,band_moment_cancellation_patch hs p hg⟩)
  have he : higherTestDensity S 1 0 0 (bandCurlFlux N (gapBaseGradient S g)) 0 ψ = J := by
    funext x
    simp [J,band_curl_pair,higherTestDensity,bandCurlFlux]
  rw [he] at h
  exact h

end RemovableSingularityLean.Weights
