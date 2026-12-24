/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Variation
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith

/-!
# Openness of a reference graph contained in the surface

§4 and §6. The vertical retraction takes a neighborhood
to the given graph. Composing with a local defining function proves
that the vertical derivative is nonzero. Strict differentiability
then rules out a second zero on the same short vertical segment.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology
open scoped NNReal

theorem tube_side_open {S U : Set E3} {h : E3 → ℝ} {e : E3}
    (hs : embedded_surface S) (ho : IsOpen U) (he : ‖e‖ = 1)
    (ht : ∀ z t, h (z + t • e) = h z + t)
    (hsub : {z ∈ U | h z = 0} ⊆ S)
    {x : E3} (hx : x ∈ U) (hz : h x = 0) (hd : DifferentiableAt ℝ h x) :
    {z ∈ U | h z = 0} ∈ 𝓝[S] x := by
  obtain ⟨f,hf,hn,hdef⟩ := hs x (hsub ⟨hx,hz⟩)
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf
  rw [mfderiv_eq_fderiv] at hn
  let g := fun z => z - h z • e
  have hg : HasFDerivAt g
      (ContinuousLinearMap.id ℝ E3 - (fderiv ℝ h x).smulRight e) x :=
    (hasFDerivAt_id x).sub (hd.hasFDerivAt.smul_const e)
  have hgx : g x = x := by simp only [g,hz,zero_smul,sub_zero]
  have hlim : Tendsto g (𝓝 x) (𝓝 x) := by
    simpa only [hgx] using hg.continuousAt.tendsto
  have heq : f ∘ g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hlim.eventually hdef,hlim.eventually (ho.mem_nhds hx)] with z hz' hu
    apply hz'.mp
    refine hsub ⟨hu,?_⟩
    rw [show g z = z + (-h z) • e by rw [neg_smul,← sub_eq_add_neg],ht,add_neg_cancel]
  have hne : fderiv ℝ f x e ≠ 0 := by
    have H := (hc.differentiableAt (by decide)).hasFDerivAt
    have H' : HasFDerivAt f (fderiv ℝ f x) (g x) := by rwa [hgx]
    have hz' := ((H'.comp x hg).congr_of_eventuallyEq heq.symm).unique
      (hasFDerivAt_const (0 : ℝ) x)
    intro hzero
    have hnn : fderiv ℝ f x ≠ 0 := hn
    apply hnn
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun hz' v
    change fderiv ℝ f x (v - fderiv ℝ h x v • e) = 0 at hv
    rw [map_sub,map_smul,hzero,smul_zero,sub_zero] at hv
    exact hv
  have hpos : 0 < ‖fderiv ℝ f x e‖₊ := by
    exact norm_pos_iff.mpr hne
  obtain ⟨V,hV,happrox⟩ := (hc.hasStrictFDerivAt_fderiv (by decide)).approximates_deriv_on_nhds
    (c := ‖fderiv ℝ f x e‖₊ / 2) (Or.inr (div_pos hpos (by norm_num)))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hdef,heq,hV,hlim.eventually hV,ho.mem_nhds hx] with y hy hy' hv hv' hu hys
  have H := happrox y hv (g y) hv'
  have hy₀ : f (g y) = 0 := hy'
  rw [hy.mp hys,hy₀,sub_zero,zero_sub,norm_neg,
    show y - g y = h y • e from sub_sub_cancel y _,map_smul,norm_smul,norm_smul,
    he,mul_one,NNReal.coe_div,NNReal.coe_ofNat,coe_nnNorm] at H
  refine ⟨hu,?_⟩
  by_contra hny
  nlinarith only [H,mul_pos (norm_pos_iff.mpr hny) (norm_pos_iff.mpr hne)]

end RemovableSingularityLean.OneSidedCurvature
