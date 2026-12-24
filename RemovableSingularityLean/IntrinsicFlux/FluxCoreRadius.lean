/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedRadius
import RemovableSingularityLean.IntrinsicFlux.FluxCutTensor
import RemovableSingularityLean.IntrinsicFlux.FluxCutGradient
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusRayData
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusSize
import RemovableSingularityLean.IntrinsicFlux.FluxTurnErrorBound
import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The adjusted logarithmic gradient on the punctured cores

§5. Use the outer estimate only on the annulus
where the derivative of the angular cutoff can contribute.
On the inner half the angular factor vanishes. The constants
precede translations, rescalings and the choice of cells.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1

theorem flux_core_radius {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ ≤ 1/8 ∧ 0 < B ∧
    ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S V W K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ},
      embedded_surface S → proper_in S W → IsOpen W → massStationary G S →
      0 < d → d ≤ ρ → 0 < k → K ⊆ ball (0:E3) (1/4) →
      FluxTurnSelection S V K H d k P A T →
      ∀ {x : E3}, x ∈ S → closedBall x (13/4*d) ⊆ V →
        x ∉ fluxOmega S P d k → x ∉ P →
      let s := fluxRadius S P d k
      let Y := fun y => Real.log (fluxAdjustedRadius G S P d k y)
      0 < s x ∧ DifferentiableWithinAt ℝ Y S x ∧
        ‖fluxIntrinsicTensor G S x (gapBaseGradient S Y x)‖ ≤ B / s x := by
  obtain ⟨C,hC,hout⟩ := flux_ray_radius hl hb hh hf hell
  obtain ⟨M,hM,hsize⟩ := flux_radius_size hl hb hh hf hell
  obtain ⟨D₀,hD,hgauss⟩ := flux_scaled_gauss hl hb hh hf hell
  obtain ⟨L,hL,hcut⟩ := flux_radius_cut.2.2.2.2
  have hc : ContinuousAt (fun d : ℝ => D₀ * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, D₀ * (2*d)^2 < 1 / 8 := hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η,hη,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min (1/8) (η/2),C*14+M+(1+2*L*M)*M,by positivity,min_le_left _ _,by positivity,?_⟩
  intro c τ hτ G S V W K P H d k A T hs hp ho hstat hd hρ hk hK hsel x hx hbuf hn hxP s Y
  obtain ⟨hd',hdη⟩ := le_min_iff.mp hρ
  have hsm : D₀ * (2*d)^2 < 1 / 8 := by
    apply hsmall
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    linarith only [hη,hdη]
  obtain ⟨p,hp',θ,hθ,t,ht,rfl,htl,hdis⟩ :=
    flux_core_branch hs hd hk hsel hx hbuf hn hxP
  let x := (A p (t,θ)).1
  let l₀ := k * cappedRadius S d p / 20
  let e := fluxDirection S s x
  let Z := fun y => Real.log (fluxOuterRadius G S s y)
  have hl₀ : 0 < l₀ := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp'.1).1)) (by norm_num)
  obtain ⟨_,hx',hxt,hsx,hk₀,hds,hgrad,hu,htan⟩ := flux_radius_ray_data hs hd hk hK hsel hp' hθ ht
  obtain ⟨hb₀,ha,hPe⟩ := hsize c τ hτ hs hx hx' hu htan
  obtain ⟨hZ,herr⟩ := hout c τ hτ hs hd hk hK hsel hp' hθ ht
  have hdist : intrinsicEDist S p x ≤ E l₀ := hdis.trans_le (ENNReal.ofReal_le_ofReal htl)
  obtain ⟨hY,heq⟩ := flux_cut_gradient hs hx hsx hds hZ
    (flux_adjusted_log hs hd hk hsel hx hp'.1 hdist G)
  have hb' : |Z x - Real.log (s x)| ≤ M := by
    unfold Z fluxOuterRadius
    rw [Real.log_mul hsx.ne' (Real.exp_pos _).ne',Real.log_exp,add_sub_cancel_left]
    exact hb₀
  refine ⟨hsx,hY,flux_cut_tensor (R₀ := gapBaseGradient S Z x) (t := t) (C := C*14) hl₀ ⟨ht.1,htl⟩ hxt
    (by positivity) hM.le hL.le hcut ha hb' hPe hu ?_ ?_⟩
  · intro ht₀
    have hg := hgauss hτ hs hstat
    have hu' := (flux_annulus_error_bound hs hp ho hd hd' hk hK hsel hD hsm.le hg hp'
      θ hθ t ⟨ht₀,ht.2⟩).2
    refine herr.trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have h₀ := (le_div_iff₀' hsx).mpr hk₀
    exact (add_le_add h₀ hu').trans_eq (by rw [← add_div]; norm_num [s])
  · have hh' : s x - l₀ = t := by rw [show s x = l₀+t from hxt,add_sub_cancel_left]
    change gapBaseGradient S Y x = fluxRadiusCut ((s x-l₀)/l₀) • gapBaseGradient S Z x +
      ((1-fluxRadiusCut ((s x-l₀)/l₀))/s x + deriv fluxRadiusCut ((s x-l₀)/l₀) / l₀ *
        (Z x - Real.log (s x))) • gapBaseGradient S s x at heq
    rw [hh',show gapBaseGradient S s x = e from hgrad] at heq
    exact heq
end RemovableSingularityLean.IntrinsicFlux
