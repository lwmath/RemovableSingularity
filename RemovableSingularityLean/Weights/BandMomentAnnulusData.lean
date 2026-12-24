/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusFields
public import RemovableSingularityLean.Weights.BandMomentAnnulusSigned
public import RemovableSingularityLean.Weights.BandMomentAnnulusIntegrable
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.Linarith

/-!
# Common integrability data for one annulus

§7. All seven integrability assertions
for the signed and stability estimates follow from the same
selection and the regularity of the current weight on its domain.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric Filter MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open scoped Topology ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "U" => ball (0 : E3) 1

theorem band_moment_annulus_data {S V K P A₀ : Set E3} {F : E3 → E3 → ℝ}
    {H d k l η R M : ℝ} {j : ℕ} {δ : ℕ → ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    {χ W w : E3 → ℝ} {φ : ℝ → ℝ}
    (hl : 0 < l) (hh : ∀ x z (t : ℝ), F x (t • z) = |t| * F x z)
    (hs : embedded_surface S) (hP : ContinuousOn (fun x => joP F (x,gapBaseNormal S x x)) S)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hr : bandRegular E3 S (countDomain S M δ j) W) (hR : 0 < R)
    (hd : 0 < d) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hc : ContDiff ℝ ∞ φ) (hm : Monotone φ) (h₀ : ∀ x, x ≤ -1 → φ x = 0)
    (h₁ : ∀ x, 0 ≤ x → φ x = 1) (hη : η ∈ Ioc (0:ℝ) 1) (t θ C K₀ : ℝ) :
    let S' := {y : E3 | R • y ∈ S} ∩ {y | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
    let G := fun y : E3 => F ((0:E3) + R • y)
    (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry G) (y,z)) →
    (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ v, ⟪n,v⟫ = 0 →
      l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) n v v) →
    embedded_surface S' → FluxTurnSelection S' V K H d k P A T →
    IsCompact A₀ → A₀ ⊆ S' → (∀ y ∈ A₀, R • y ∈ countCore S M δ j) →
    LocallyLipschitzOn S' χ → LocallyLipschitzOn S' w →
    (∀ y ∈ S', χ y ≠ 0 ∨ gapBaseGradient S' χ y ≠ 0 → y ∈ A₀) →
    (∀ y ∈ S', χ y ≠ 0 → w =ᶠ[𝓝[S'] y] (fun z => W (R • z))) →
    (∀ y ∈ S', χ y ≠ 0 → closedBall y (30*d) ⊆ V) →
    let s := fluxRadius S' P d k
    let r := fluxAdjustedRadius G S' P d k
    let f := fun y => χ y * √(w y * bandPsi φ η t (s y))
    let b := fun y => bandMomentSlope φ η t (s y)
    let g := fun y => f y * √(b y)
    let Ω := fluxOmega S' P d k
    let e := fluxDirection S' s
    let q := fun y => χ y^2 * w y
    let Z := fun y => ‖y‖⁻¹ • bandZ S' w θ y
    let r₁ := fun y => 2*χ y*w y*⟪gapBaseGradient S' χ y,e y⟫ +
      θ*q y*⟪‖y‖⁻¹ • bandR S' y,e y⟫
    let a := fun y => fluxRadialA G S' y (e y)
    let D := fun y => gapBaseGradient S' (fun z => log (r z)) y
    let D₀ := fun y => b y • D y
    let D₁ := fun y => b y • fluxIntrinsicTensor G S' y (D y)
    let X₀ := fun y => f y^2 * ⟪D₁ y,D₀ y⟫
    let Y₀ := fun y => f y^2 * ⟪D₁ y,Z y⟫
    let Z₀ := fun y => f y^2 * ‖Z y‖^2
    let Zp := fun y => f y^2 * ⟪fluxIntrinsicTensor G S' y (Z y),Z y⟫
    let C₀ := fun y => if f y = 0 then 0 else
      r₁ y * bandPsi φ η t (s y) * b y * a y / s y
    let L := fun y => (K₀ * (2*√(w y * bandPsi φ η t (s y))*‖gapBaseGradient S' χ y‖))^2 +
      (K₀ * (|θ*f y| * ‖y‖⁻¹))^2 + (|R| * |C*f y|)^2
    let V₁ := fun y => (f y/‖y‖)^2 + (√(w y * bandPsi φ η t (s y)) * ‖gapBaseGradient S' χ y‖)^2
    ContinuousOn s A₀ → (∀ y ∈ A₀, 0 < s y) →
    IntegrableOn (fluxOrdinaryEnergy S' χ) S' μ →
    LocallyLipschitzOn S' f → LocallyLipschitzOn S' g →
    IntegrableOn (fun y => f y^2 * ‖fluxRadiusDefect G S' P d k y‖^2) S' μ →
    IntegrableOn (fluxOrdinaryEnergy S' f) S' μ → IntegrableOn (fun y => (f y/s y)^2) S' μ →
      (∀ y ∈ S', χ y ≠ 0 → bandZ S' w θ y = bandZ S W θ (R • y) ∧
        fluxIntrinsicTensor G S' y = fluxIntrinsicTensor F S (R • y)) ∧
      ContinuousOn Z {y ∈ S' | f y ≠ 0} ∧
      IntegrableOn C₀ Ω μ ∧ IntegrableOn X₀ S' μ ∧ IntegrableOn Y₀ S' μ ∧
      IntegrableOn Z₀ S' μ ∧ IntegrableOn L S' μ ∧ IntegrableOn V₁ S' μ ∧ IntegrableOn Zp S' μ := by
  intro S' G hF hell hs' hsel hA hA' hU hχ hw' hz he hbuf s r f b g Ω e q Z r₁ a D D₀ D₁
    X₀ Y₀ Z₀ Zp C₀ L V₁ hsc hs₀ hiχ hf hg hE he' hi
  have hx (y) (hy : y ∈ S') : 0 < ‖y‖ := lt_trans (by norm_num) hy.2.1
  obtain ⟨heq,hZ,hiZ,hiP⟩ := band_moment_annulus_fields (c := χ) (w := w) (θ := θ)
    hh hs hP hw hr hR hs' hA hA' hU (fun y h hn => ⟨hz y h (Or.inl hn),he y h hn⟩)
    (fun _ _ h => left_ne_zero_of_mul h) hf.continuousOn he'
  have hcost := band_moment_annulus_integrable hc hs' hA hA' (fun y h => hx y (hA' h))
    hsc hs₀ hχ.continuousOn hw'.continuousOn hz hiχ η t θ
  obtain ⟨hiV,hiL⟩ := hcost R K₀ C
  obtain ⟨B,_,hsize,_⟩ := white_coefficient_bounds hF
  let B' := max (1/l) B
  have hu (x) (h : x ∈ S') : x ∈ U :=
    mem_ball_zero_iff.mpr (lt_trans h.2.2 (by norm_num))
  have hB (x) (h : x ∈ S') : ‖joP G (x,gapBaseNormal S' x x)‖ ≤ B' := by
    have hn := norm_gapBaseNormal hs' h
    exact (hsize (x,gapBaseNormal S' x x) ⟨mem_closedBall_zero_iff.mpr
      (h.2.2.le.trans (by norm_num)),mem_closedBall_zero_iff.mpr
      (hn.le.trans (by norm_num)),hn.ge⟩).1.trans (le_max_right _ _)
  have hc' := (hcost 0 B' 0).2
  simp only [abs_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at hc'
  obtain ⟨hiC,hiX,hiY⟩ := band_moment_annulus_signed (F := G) hl (le_max_left _ B)
    (fun _ _ => hh _) hF hell hs' hu hB hd hk hK hsel hc hm h₀ h₁ hη hχ hw' hbuf
    θ t hf hg (fun x h _ => norm_pos_iff.mp (hx x h)) hZ hi hE hc' hiZ
  exact ⟨heq,hZ,hiC,hiX,hiY,hiZ,hiL,hiV,hiP⟩

end RemovableSingularityLean.Weights
