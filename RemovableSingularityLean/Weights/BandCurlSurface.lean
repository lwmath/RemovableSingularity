/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlOrientation
import RemovableSingularityLean.OneSidedCurvature.HigherChartTest
import RemovableSingularityLean.OneSidedCurvature.HigherChartArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-!
# Weak curl on a surface chart

§7. The signed area factors in the planar exterior product
and in the test flux agree. Only local differentiability along the
graph is used for the Lipschitz coefficient.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory OneSidedCurvature LocalGeometry Filter Topology
open InnerProductSpace Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {S : Set E3} {X : Plane → E3} {x : Plane} {h w : E3 → ℝ} {ν : E3}
  {σ : ℝ} {n : E3 → E3}

local notation "B" => ball (0:Plane)
local notation "K" => closedBall (0:Plane)
local notation "μ" => surfaceMeasure E3

variable {Q : E3 →L[ℝ] Plane} {c : E3} {r R : ℝ} {C : ℝ≥0} {O : Set E3}

theorem band_curl_surface (hs : embedded_surface S) (hr : 0 < r)
    (hrR : r < R) (hR : R < 1)
    (hc : ∀ x ∈ B 1, ContDiffAt ℝ 2 X x) (hm : ∀ x ∈ B 1, X x ∈ S)
    (hq : ∀ x ∈ B 1, Q (X x - c) = x) (ho : S ∩ O ⊆ X '' B r)
    (hn : ∀ x ∈ K R, ‖n (X x)‖ = 1 ∧ ContinuousAt n (X x))
    (ht : ∀ x ∈ K R, ∀ i, ⟪n (X x),D X x (b i)⟫ = 0)
    (hh : ∀ x ∈ K R, ContDiffAt ℝ 1 h (X x) ∧ 0 < h (X x))
    (hl : LipschitzOnWith C (w ∘ X) (K R))
    (hd : ∀ᵐ x ∂volume.restrict (B R), DifferentiableAt ℝ w (X x)) :
    let V := bandHeightField S h w
    let d := bandCurlDensity S n h w
    IntegrableOn d (S ∩ O) μ ∧ higherLocalTest S O 1 d 0 (bandCurlFlux n V) 0 := by
  intro V d
  let g := fun z => Real.log (h z)
  let J := fun x => (joArea X x)⁻¹
  have hsub : K R ⊆ B 1 := closedBall_subset_ball hR
  have hsub' : B r ⊆ K R := (ball_subset_ball hrR.le).trans ball_subset_closedBall
  have hc' (x) (hx : x ∈ K R) := hc x (hsub hx)
  have hc₀ (x) (hx : x ∈ B r) := hc' x (hsub' hx)
  have hq₀ (x) (hx : x ∈ B r) := hq x (hsub (hsub' hx))
  have hi (x) (hx : x ∈ K R) : Function.Injective (D X x) :=
    Function.LeftInverse.injective (higher_projection_deriv hc hq x (hsub hx))
  have hJ (x) (hx : x ∈ B r) : J x * joArea X x = 1 :=
    inv_mul_cancel₀ (gapJac_pos (hi x (hsub' hx))).ne'
  have hm' (x) (hx : x ∈ K R) : ∀ᶠ z in 𝓝 x, X z ∈ S :=
    (isOpen_ball.eventually_mem (hsub hx)).mono hm
  obtain ⟨σ,hσ,hor⟩ := tube_orientation (N := n ∘ X) hc' hi (fun x hx =>
    ((hn x hx).2.comp (hc' x hx).continuousAt).continuousWithinAt)
    (fun x hx => (hn x hx).1) ht
  have hσ' : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hg (x) (hx : x ∈ K R) : ContDiffAt ℝ 1 g (X x) :=
    (hh x hx).1.log (hh x hx).2.ne'
  have hd' : ∀ᵐ x ∂volume.restrict (B R), DifferentiableAt ℝ (w ∘ X) x := by
    filter_upwards [hd,ae_restrict_mem measurableSet_ball] with x hw hx
    exact hw.comp x ((hc' x (ball_subset_closedBall hx)).differentiableAt (by decide))
  obtain ⟨hI,hW⟩ := band_curl_wedge (g := g ∘ X) hr hrR hl hd'
    (fun x hx => (hg x hx).comp x ((hc' x hx).of_le (by decide)))
  have heq : ∀ᵐ x ∂volume.restrict (B r),
      d (X x) / J x = σ * bandCurlWedge (w ∘ X) (g ∘ X) x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR.le) hd] with x hx hw
    have H := hsub' hx
    have hX := (hc' x H).differentiableAt (by decide)
    have he := band_curl_area (hor x H) (band_curl_tangent hs hX (hm' x H) hw)
      (band_curl_tangent hs hX (hm' x H) ((hg x H).differentiableAt one_ne_zero))
    rw [← he,← mul_assoc,← mul_assoc,hσ',one_mul]
    exact (div_inv_eq_mul _ _).trans (mul_comm _ _)
  constructor
  · apply IntegrableOn.mono_set _ ho
    apply (higher_area_disk hc₀ hq₀ hJ d).1.mpr
    exact (hI.const_mul σ).congr (heq.mono fun _ h => h.symm)
  intro ψ hψ hsup
  have hU : tsupport ψ ∩ S ⊆ X '' B r := fun _ hz => ho ⟨hz.2,hsup hz.1⟩
  obtain ⟨φ,hφ,hk,ht',he⟩ := higher_chart_cutoff (hrR.trans hR) hc hm hq hψ hU
  obtain ⟨hint,hzero⟩ := hW φ hφ hk ht'
  let a := fun x => φ x * bandCurlWedge (w ∘ X) (g ∘ X) x + w (X x) * bandCurlWedge φ (g ∘ X) x
  let L := higherTestDensity S 1 d 0 (bandCurlFlux n V) 0 ψ
  obtain ⟨hIt,_,hA⟩ := higher_area_supported hs (fun x hx => hm x (hsub (hsub' hx)))
    hc₀ hq₀ hJ L (fun _ hz h => higher_test_vanish fun hu => h (hU ⟨hu,hz⟩))
  have hD : ∀ᵐ x ∂volume.restrict (B r), L (X x) / J x = σ * a x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,heq] with x hx hv
    have H := hsub' hx
    have hX := (hc' x H).differentiableAt (by decide)
    have hφx : φ x = ψ (X x) := (he x (hsub H)).self_of_nhds
    have hpair := band_curl_area (hor x H)
      (fun i => higher_chart_deriv hs hX (hm' x H) (hψ.differentiable one_ne_zero _)
        (he x (hsub H)) (b i))
      (band_curl_tangent hs hX (hm' x H) ((hg x H).differentiableAt one_ne_zero))
    have hflux : ⟪bandCurlFlux n V (X x),gapBaseGradient S ψ (X x)⟫ / J x =
        σ * (w (X x) * bandCurlWedge φ (g ∘ X) x) := by
      unfold V bandCurlFlux J
      rw [band_curl_height S ((hh x H).1.differentiableAt one_ne_zero) (hh x H).2,
        ← tubeCrossL_apply,map_smul,← smul_neg,real_inner_smul_left,← hpair,band_curl_pair]
      simp only [Function.comp_apply,tubeCrossL_apply,g,div_inv_eq_mul]
      rw [mul_left_comm σ,← mul_assoc σ,← mul_assoc σ,hσ']
      ring
    simp only [L,higherTestDensity,Real.rpow_zero,one_mul,zero_mul,zero_smul,zero_add,a,hφx]
    rw [add_div,mul_div_assoc,hv,hflux]
    ring
  refine ⟨hIt.mpr ((hint.const_mul σ).congr (hD.mono fun _ h => h.symm)),?_⟩
  change (∫ z in S, L z ∂μ) = 0
  rw [hA,integral_congr_ae hD,integral_const_mul]
  change svAreaFactor * (σ * ∫ x in B r, a x) = 0
  rw [show (∫ x in B r, a x) = 0 from hzero,mul_zero,mul_zero]

end RemovableSingularityLean.Weights
