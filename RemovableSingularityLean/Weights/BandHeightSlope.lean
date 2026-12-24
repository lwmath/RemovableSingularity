/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandHeightMatch
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedHeight
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Small physical slope of each noncentral continuation

§6. The graph scale in the height cancels the inverse
scale in the coordinate derivative. This is an absolute slope
bound, prior to estimating the logarithmic height derivative.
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

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : E3 → ℝ}

theorem band_height_slope (hpx : p x = x) (hmem : ∀ᶠ z in 𝓝 x, p z ∈ S)
    (hp : ContDiffAt ℝ 1 p x) (hn : ContDiffAt ℝ 1 n x)
    (hsign : ∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = n z ∨
      gapBaseNormal S (p z) (p z) = -n z)
    (h0 : 0 < ‖p x‖) (ha : ContinuousAt a x)
    (hm : ∀ᶠ z in 𝓝 x, bandPoint (p z) (n z) (a z) ∈ S)
    (hs : embedded_surface S) (hpd : ‖fderiv ℝ p x‖ ≤ 1) (hb : 0 < b)
    (he : e = n x ∨ e = -n x) (hy : t • e = (a x * ‖p x‖) • n x)
    {C K : ℝ} (h : tubeFixedHeight S x e b t C K ε) :
    t ≤ b * ε ∧ ‖fderiv ℝ (fun z => a z * ‖p z‖) x‖ ≤ ε := by
  obtain ⟨j,u,v,H,hunit,hj,hu,hv,hu0,hdu,hv0,_,_,_,_,hh0,_,_,hl⟩ := h
  have hd : (0 : Plane) ∈ ball 0 (1/2) := mem_ball_self (by norm_num)
  obtain ⟨hh,hpos,heps,hder,_⟩ := hl 0 hd
  refine ⟨by rw [hh0] at heps; exact (div_le_iff₀' hb).mp heps,?_⟩
  obtain ⟨q,hq,hc,hqd,heq⟩ := band_height_match hp hn h0 ha hm hs hmem hsign hpx hpd hb
    he hy hu hv hunit hj hu0 hdu hv0 hh0 hh.continuousAt (by
      filter_upwards [isOpen_ball.mem_nhds hd] with w hw
      obtain ⟨_,h₁,_,_,_,_,_,h₂,h₃⟩ := hl w hw
      exact ⟨h₁,h₂,h₃⟩)
  have hc' : HasFDerivAt H (fderiv ℝ H 0) (q x) := by
    rw [hq]
    exact (hh.differentiableAt one_ne_zero).hasFDerivAt
  have hD := (hc'.comp x hc.hasFDerivAt).const_smul b
  have hL : ‖b • (fderiv ℝ H 0).comp (fderiv ℝ q x)‖ ≤ ε := by
    rw [norm_smul,Real.norm_of_nonneg hb.le]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hb.le).trans ?_
    have hε := hpos.trans_le heps
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hder hqd (norm_nonneg _) hε.le) hb.le).trans_eq ?_
    rw [mul_left_comm,mul_inv_cancel₀ hb.ne',mul_one]
  have hne : a x ≠ 0 := by
    have hz := heq.self_of_nhds
    rw [hq] at hz
    intro he'
    rw [he',abs_zero,zero_mul] at hz
    exact (mul_pos hb hpos).ne hz
  rcases lt_or_gt_of_ne hne with hneg|hpos'
  · have hh' : (fun z => a z * ‖p z‖) =ᶠ[𝓝 x] fun z => -(b * H (q z)) := by
      filter_upwards [ha.eventually (gt_mem_nhds hneg),heq] with z hz hz'
      rw [← hz',abs_of_neg hz,neg_mul,neg_neg]
    rw [(hD.neg.congr_of_eventuallyEq hh').fderiv,norm_neg]
    exact hL
  have hh' : (fun z => a z * ‖p z‖) =ᶠ[𝓝 x] fun z => b * H (q z) := by
    filter_upwards [ha.eventually (lt_mem_nhds hpos'),heq] with z hz hz'
    rwa [abs_of_pos hz] at hz'
  rw [(hD.congr_of_eventuallyEq hh').fderiv]
  exact hL

end RemovableSingularityLean.Weights
