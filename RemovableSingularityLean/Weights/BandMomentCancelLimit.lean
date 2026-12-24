/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCancellation
public import Mathlib.MeasureTheory.Function.L2Space
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

/-!
# Passing the Jacobian identity to the limiting gradients

§7. The radial cutoff and the fields have different
approximations. Pass to the limit first in the supported factor,
then in the other one, with a fixed L² vector in each pairing.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry RemovalCriteria IntrinsicFlux
open Filter Topology
open scoped ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3

variable {S : Set E3} {N : E3 → E3}

private theorem band_moment_rotate_limit (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    {u : ℕ → E3 → E3} {v w : E3 → E3}
    (hu : ∀ n, MemLp (u n) 2 ((μ).restrict S)) (hv : MemLp v 2 ((μ).restrict S))
    (hw : MemLp w 2 ((μ).restrict S))
    (ht : Tendsto (fun n => eLpNorm (u n-v) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    let J := fun f : E3 → E3 => fun x => bandCurlPair (N x) (w x) (f x)
    IntegrableOn (J v) S μ ∧ Tendsto (fun n => ∫ x in S, J (u n) x ∂μ) atTop
      (𝓝 (∫ x in S, J v x ∂μ)) := by
  intro J
  let Z := fun x => -tubeCross (N x) (w x)
  have hm := measurableSet_gap_surface hs
  have hZ : MemLp Z 2 ((μ).restrict S) := by
    have h' : Continuous (fun p : E3 × E3 => -tubeCrossL p.1 p.2) :=
      ((tubeCrossL.continuous.comp continuous_fst).clm_apply continuous_snd).neg
    have hz := Continuous.comp_aestronglyMeasurable₂ (g := fun a b => -tubeCrossL a b)
      h' (hc.aestronglyMeasurable hm) hw.aestronglyMeasurable
    simp only [tubeCrossL_apply] at hz
    refine hw.mono hz ?_
    filter_upwards [ae_restrict_mem hm] with x hx using band_curl_norm (hn _ hx).1 _
  have he {p : E3 → E3} (hp : MemLp p 2 ((μ).restrict S)) :
      (fun x => ⟪hZ.toLp Z x,hp.toLp p x⟫) =ᵐ[(μ).restrict S] J p := by
    filter_upwards [hZ.coeFn_toLp,hp.coeFn_toLp] with x hx hx'
    rw [hx,hx']
    exact (band_curl_pair _ _ _).symm
  refine ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hZ.toLp Z) (hv.toLp v)).congr (he hv),?_⟩
  have heq {p : E3 → E3} (hp : MemLp p 2 ((μ).restrict S)) :
      ⟪hZ.toLp Z,hp.toLp p⟫ = ∫ x in S, J p x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae (he hp)
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu v hv).mpr ht
  simpa only [heq] using (tendsto_const_nhds (x := hZ.toLp Z)).inner (𝕜 := ℝ) h

private theorem band_moment_swap (n a b : E3) :
    bandCurlPair n a b = -bandCurlPair n b a := by
  have h := band_curl_self n (a+b)
  simp only [map_add,add_apply,band_curl_self,zero_add,add_zero] at h
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

theorem band_moment_cancellation_limit {g ψ : ℕ → E3 → ℝ} {v w : E3 → E3}
    (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hg : ∀ n, ContDiff ℝ 1 (g n)) (hψ : ∀ n, ContDiff ℝ 1 (ψ n))
    (hk : ∀ n, IsCompact (S ∩ tsupport (ψ n)))
    (hg' : ∀ n, MemLp (gradient (g n)) 2 ((μ).restrict S))
    (hψ' : ∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S))
    (hv : MemLp v 2 ((μ).restrict S)) (hw : MemLp w 2 ((μ).restrict S))
    (htv : Tendsto (fun n => eLpNorm (gradient (g n)-v) 2 ((μ).restrict S)) atTop (𝓝 0))
    (htw : Tendsto (fun n => eLpNorm (gradient (ψ n)-w) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    IntegrableOn (fun x => bandCurlPair (N x) (v x) (w x)) S μ ∧
      (∫ x in S, bandCurlPair (N x) (v x) (w x) ∂μ) = 0 := by
  have hzero (n m : ℕ) :
      (∫ x in S, bandCurlPair (N x) (gradient (g n) x) (gradient (ψ m) x) ∂μ) = 0 := by
    refine Eq.trans (setIntegral_congr_fun (measurableSet_gap_surface hs) ?_)
      (band_moment_cancellation hs hc hn (hg n) (hψ m) (hk m)).2
    intro x hx
    obtain ⟨a,ha,he⟩ := flux_normal_chart hs hx (hc x hx)
      (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
    dsimp only
    rw [higher_gradient_local hs hx ha ((hg n).differentiable one_ne_zero x),
      higher_gradient_local hs hx ha ((hψ m).differentiable one_ne_zero x),
      ← he.self_of_nhdsWithin hx]
    have hnon (u : E3) : bandCurlPair (N x) (N x) u = 0 := by
      rw [band_moment_swap,band_curl_normal,neg_zero]
    simp [map_sub,map_smul,sub_apply,smul_apply,hnon,band_curl_normal]
  have hfixed (n : ℕ) :
      (∫ x in S, bandCurlPair (N x) (w x) (gradient (g n) x) ∂μ) = 0 := by
    have h := (band_moment_rotate_limit hs hc hn hψ' hw (hg' n) htw).2
    have hh := tendsto_nhds_unique h (tendsto_const_nhds.congr (fun m => (hzero n m).symm))
    simp_rw [band_moment_swap _ (w _) _,integral_neg,hh,neg_zero]
  have h := (band_moment_rotate_limit hs hc hn hg' hv hw htv).2
  have hh := tendsto_nhds_unique h (tendsto_const_nhds.congr (fun n => (hfixed n).symm))
  refine ⟨(band_moment_rotate_limit hs hc hn hψ' hw hv htw).1,?_⟩
  simp_rw [band_moment_swap _ (v _) _,integral_neg,hh,neg_zero]

end RemovableSingularityLean.Weights
