/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRadialChange
public import RemovableSingularityLean.Weights.BandCubeCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optional even factor in the two operator measures

§6. Normalize the two chords before evaluating
the factor. The derivative bound is used only at unit directions.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Real Set Filter
open scoped Topology ContDiff

local notation "D₃" => E3 × E3 × E3
local notation "u" => (fun x : E3 => ‖x‖⁻¹ • x)

private theorem band_factor_unit {x : E3} (hx : 0 < ‖x‖) : ‖u x‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']

private theorem band_factor_chord {f : D₃ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x : E3, ‖x‖ < 1 → ∀ v n : E3, ‖v‖ = 1 → ‖n‖ = 1 →
      ContDiffAt ℝ 1 f (x,v,n) ∧ ‖fderiv ℝ f (x,v,n)‖ ≤ K)
    {a b : D₃} (ha : ‖a.1‖ < 1) (hb : ‖b.1‖ < 1)
    (hv : ‖a.2.1‖ = 1) (hn : ‖a.2.2‖ = 1) (hv' : ‖b.2.1‖ = 1) (hn' : ‖b.2.2‖ = 1)
    (hd : ‖b-a‖ ≤ 1/2) : |f b - f a| ≤ (K*4)*‖b-a‖ := by
  let R : D₃ → D₃ := fun z => (z.1,u z.2.1,u z.2.2)
  let V := ball (0:E3) 1 ×ˢ (closedBall a.2.1 (1/2) ×ˢ closedBall a.2.2 (1/2))
  have hc : Convex ℝ V := (convex_ball _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have h (z : D₃) (hz : z ∈ V) :
      DifferentiableAt ℝ (f ∘ R) z ∧ ‖fderiv ℝ (f ∘ R) z‖ ≤ K*4 := by
    have low {x y : E3} (hy : ‖y‖ = 1) (hx : x ∈ closedBall y (1/2)) : 1/2 ≤ ‖x‖ := by
      have hi := norm_sub_norm_le y x
      rw [norm_sub_rev] at hi
      linarith only [hi,hy,mem_closedBall_iff_norm.mp hx]
    have h₁ := low hv hz.2.1
    have h₂ := low hn hz.2.2
    have h₁' : 0 < ‖z.2.1‖ := by linarith
    have h₂' : 0 < ‖z.2.2‖ := by linarith
    have hu {x : E3} (hx : 0 < ‖x‖) : DifferentiableAt ℝ u x :=
      (((differentiableAt_id.norm ℝ (norm_pos_iff.mp hx)).inv hx.ne').smul differentiableAt_id)
    have hR : DifferentiableAt ℝ R z := differentiableAt_fst.prodMk
      (((hu h₁').comp z (differentiableAt_fst.comp z differentiableAt_snd)).prodMk
       ((hu h₂').comp z (differentiableAt_snd.comp z differentiableAt_snd)))
    obtain ⟨hF,hB⟩ := hf _ (mem_ball_zero_iff.mp hz.1) _ _
      (band_factor_unit h₁') (band_factor_unit h₂')
    have hF' : DifferentiableAt ℝ f (R z) := hF.differentiableAt one_ne_zero
    refine ⟨hF'.comp z hR,?_⟩
    rw [fderiv_comp z hF' hR]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hB ?_ (norm_nonneg _) hK)
    refine hR.hasFDerivAt.le_of_lip' (by norm_num) ?_
    filter_upwards [((continuous_fst.comp continuous_snd).norm.continuousAt.eventually
      (lt_mem_nhds h₁')),((continuous_snd.comp continuous_snd).norm.continuousAt.eventually
      (lt_mem_nhds h₂'))] with w hw₁ hw₂
    have hcl {x y : E3} (hx : 1/2 ≤ ‖x‖) (hy : 0 < ‖y‖) (hl : ‖y-x‖ ≤ ‖w-z‖) :
        ‖u y-u x‖ ≤ 4*‖w-z‖ := by
      have hi := band_unit_change (by linarith : 0 < ‖x‖) hy
      rw [norm_sub_rev x y,norm_sub_rev (u x)] at hi
      linarith only [hi,hl,mul_le_mul_of_nonneg_right hx (norm_nonneg (u y-u x))]
    have hws : ‖w.1-z.1‖ ≤ ‖w-z‖ ∧ ‖w.2.1-z.2.1‖ ≤ ‖w-z‖ ∧ ‖w.2.2-z.2.2‖ ≤ ‖w-z‖ := by
      simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
      exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    rw [Prod.norm_def,Prod.norm_def ((R w - R z).2)]
    exact max_le (hws.1.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)))
      (max_le (hcl h₁ hw₁ hws.2.1) (hcl h₂ hw₂ hws.2.2))
  have ha' : a ∈ V := ⟨mem_ball_zero_iff.mpr ha,mem_closedBall_self (by norm_num),
    mem_closedBall_self (by norm_num)⟩
  have hb' : b ∈ V := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at hd
    exact ⟨mem_ball_zero_iff.mpr hb,mem_closedBall_iff_norm.mpr hd.2.1,
      mem_closedBall_iff_norm.mpr hd.2.2⟩
  have H := hc.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (h z hz).1)
    (fun z hz => (h z hz).2) ha' hb'
  simpa only [Function.comp_apply,R,hv,hn,hv',hn',inv_one,one_smul,Prod.mk.eta,
    Real.norm_eq_abs] using H

theorem band_cube_factor {f : D₃ → ℝ} {K m ξ τ p t : ℝ} {b : Fin 3 → ℝ}
    (hK : 0 ≤ K) (hm : 0 < m) (hξ : 0 < ξ)
    (hf : ∀ x : E3, ‖x‖ < 1 → ∀ v n : E3, ‖v‖ = 1 → ‖n‖ = 1 →
      ContDiffAt ℝ 1 f (x,v,n) ∧ ‖fderiv ℝ f (x,v,n)‖ ≤ K ∧
        m ≤ f (x,v,n) ∧ f (x,v,-n) = f (x,v,n))
    (hτ : τ ≤ 1/2) (hsmall : K*4*τ ≤ m*ξ)
    (hp : 0 < p) (hp' : 4*exp 1*p ≤ τ)
    {c x e n : E3} (hc : 0 < ‖c‖) (hx : 0 < ‖x‖) (hc' : ‖c‖ < 1) (hx' : ‖x‖ < 1)
    (h : bandCube p t b x = bandCube p t b c)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (ht : ‖n-e‖ ≤ τ ∨ ‖-n-e‖ ≤ τ) :
    let a := f (c,u c,e)
    let d := f (x,u x,n)
    0 < a ∧ 0 < d ∧ a ≤ d * exp ξ ∧ d ≤ a * exp ξ := by
  intro a d
  have ha : m ≤ a := (hf c hc' _ _ (band_factor_unit hc) he).2.2.1
  obtain ⟨_,_,hd,hev⟩ := hf x hx' _ _ (band_factor_unit hx) hn
  change m ≤ d at hd
  obtain ⟨w,hw,hwe,hwf⟩ : ∃ w : E3, ‖w‖ = 1 ∧ ‖w-e‖ ≤ τ ∧ f (x,u x,w) = d := by
    rcases ht with h₁|h₁
    · exact ⟨n,hn,h₁,rfl⟩
    exact ⟨-n,by rw [norm_neg,hn],h₁,hev⟩
  have hxc := band_cube_diameter hp hc h
  have hrad := band_unit_change hc hx
  rw [norm_sub_rev c x,norm_sub_rev (u c)] at hrad
  have hu : ‖u x-u c‖ ≤ τ := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [hrad,hxc,mul_le_mul_of_nonneg_right hp' hc.le]
  have hpos : 0 < 2*exp 1*p := by positivity
  have hdist : ‖(x,u x,w)-(c,u c,e)‖ ≤ τ := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff]
    exact ⟨hxc.trans ((mul_le_of_le_one_right hpos.le hc'.le).trans
      (by linarith only [hpos,hp'])),hu,hwe⟩
  have hval : |d-a| ≤ m*ξ := by
    rw [← hwf]
    exact (band_factor_chord (f := f) (a := (c,u c,e)) (b := (x,u x,w)) hK (fun y hy v z hv hz =>
      ⟨(hf y hy v z hv hz).1,(hf y hy v z hv hz).2.1⟩)
      hc' hx' (band_factor_unit hc) he (band_factor_unit hx) hw (hdist.trans hτ)).trans
        ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans hsmall)
  refine ⟨hm.trans_le ha,hm.trans_le hd,?_,?_⟩
  · linarith only [(abs_le.mp hval).1,mul_le_mul_of_nonneg_right hd hξ.le,
      mul_le_mul_of_nonneg_left (add_one_le_exp ξ) (hm.le.trans hd)]
  linarith only [(abs_le.mp hval).2,mul_le_mul_of_nonneg_right ha hξ.le,
    mul_le_mul_of_nonneg_left (add_one_le_exp ξ) (hm.le.trans ha)]

end RemovableSingularityLean.Weights
