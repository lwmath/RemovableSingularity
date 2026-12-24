/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDirection
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The scalar curl of the extended field

§7. Sum the three coordinate formulas in the same orientation.
The integrand is the actual weak curl against all tests supported
in a relatively compact window.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux MeasureTheory Topology
open scoped ContDiff ENNReal RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {S : Set E3} {N Y : E3 → E3} {L : Fin 3 → E3 → E3}

private theorem band_moment_curl_sum (n y z : E3) :
    (∑ i : Fin 3, y i * bandCurlPair n (e i) z) = bandCurlPair n y z := by
  have he : ∑ i : Fin 3, y i • e i = y := by
    simpa only [EuclideanSpace.basisFun_repr] using (e).sum_repr y
  change (∑ i, y i * (bandCurlPair n).flip z (e i)) = (bandCurlPair n).flip z y
  simp_rw [← smul_eq_mul,← map_smul]
  rw [← map_sum,he]

theorem band_moment_curl_test {O : Set E3}
    (hs : embedded_surface S) (hs' : S ⊆ closedBall (0:E3) 1) (hm : μ S < ⊤)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hk : ∀ a : E3 → ℝ, tsupport a ⊆ O → IsCompact (S ∩ tsupport a))
    (hL : ∀ i : Fin 3, ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧
      (∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S)) ∧ MemLp (L i) 2 ((μ).restrict S) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L i) 2 ((μ).restrict S)) atTop (𝓝 0) ∧
      (∀ y ∈ S, Tendsto (fun n => ψ n y) atTop (𝓝 (Y y i))) ∧
      Tendsto (fun n => eLpNorm (ψ n - fun y => Y y i) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let b := fun x => ∑ i : Fin 3, bandCurlPair (N x) (e i) (L i x)
    IntegrableOn b S μ ∧ higherLocalTest S O 1 b 0 (bandCurlFlux N Y) 0 := by
  intro b
  have hm' := measurableSet_gap_surface hs
  constructor
  · refine integrable_finsetSum _ fun i _ => ?_
    obtain ⟨_,_,_,hl,_⟩ := hL i
    let V := fun x => -tubeCross (N x) (e i)
    have hv : MemLp V 2 ((μ).restrict S) := by
      have hv' : ContinuousOn V S :=
        ((tubeCrossL.continuous.comp_continuousOn hc).clm_apply continuousOn_const).neg
      refine (band_curl_scale_bounded hs' hm (continuous_const (y := e i)) 2).mono
        (hv'.aestronglyMeasurable hm') ?_
      filter_upwards [ae_restrict_mem hm'] with x hx using band_curl_norm (hn x hx).1 _
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hv.toLp V) (hl.toLp (L i))).congr ?_
    filter_upwards [hv.coeFn_toLp,hl.coeFn_toLp] with x hx hy
    rw [hx,hy]
    exact (band_curl_pair _ _ _).symm
  intro a ha ht
  let T := fun (i : Fin 3) x => bandCurlPair (N x) (e i)
    (Y x i • gradient a x + a x • L i x)
  have hi (i : Fin 3) : IntegrableOn (T i) S μ ∧ (∫ x in S, T i x ∂μ) = 0 := by
    obtain ⟨ψ,hψ,_,hl,hd,hp,hv⟩ := hL i
    exact band_moment_direction hs hs' hm hc hn (e i) ha (hk a ht) hψ hl hd hp hv
  have he : EqOn (higherTestDensity S 1 b 0 (bandCurlFlux N Y) 0 a)
      (fun x => ∑ i, T i x) S := by
    intro x hx
    obtain ⟨g,hg,hgn⟩ := flux_normal_chart hs hx (hc x hx)
      (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
    have hgrad : ⟪bandCurlFlux N Y x,gapBaseGradient S a x⟫ =
        bandCurlPair (N x) (Y x) (gradient a x) := by
      rw [higher_gradient_local hs hx hg (ha.differentiable one_ne_zero x),
        ← hgn.self_of_nhdsWithin hx]
      change bandCurlPair (N x) (Y x) (_ - _) = _
      rw [map_sub,map_smul,band_curl_normal,smul_zero,sub_zero]
    simp only [higherTestDensity,Pi.one_apply,Real.one_rpow,one_mul,zero_mul,zero_smul,
      zero_add,hgrad,T,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
      band_moment_curl_sum]
    exact add_comm _ _
  have hj : IntegrableOn (fun x => ∑ i, T i x) S μ :=
    integrable_finsetSum _ (fun i _ => (hi i).1)
  refine ⟨hj.congr_fun he.symm hm',?_⟩
  rw [setIntegral_congr_fun hm' he,integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

end RemovableSingularityLean.Weights
