/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentAnnulusMeasurable
public import RemovableSingularityLean.Weights.BandMomentAnnulusBounds
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusAE
import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integrating the signed window terms

§7. The quadratic flux is integrable
by ellipticity and the radius defect. The mixed and cutoff terms
use the same selected radius, including the exterior indicator.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set Metric Filter MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped Topology ContDiff RealInnerProductSpace

local notation "μ" => surfaceMeasure E3
local notation "U" => ball (0 : E3) 1

theorem band_moment_annulus_signed {S V K P : Set E3} {F : E3 → E3 → ℝ}
    {H d k l B η : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
    {c W : E3 → ℝ} {φ : ℝ → ℝ}
    (hl : 0 < l) (hB : 1/l ≤ B)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hu : S ⊆ U)
    (hP : ∀ x ∈ S, ‖joP F (x,gapBaseNormal S x x)‖ ≤ B)
    (hd : 0 < d) (hk : 0 < k) (hK : K ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hc : ContDiff ℝ ∞ φ) (hm : Monotone φ) (h₀ : ∀ x, x ≤ -1 → φ x = 0)
    (h₁ : ∀ x, 0 ≤ x → φ x = 1) (hη : η ∈ Ioc (0:ℝ) 1)
    (hχ : LocallyLipschitzOn S c) (hw : LocallyLipschitzOn S W)
    (hbuf : ∀ x ∈ S, c x ≠ 0 → closedBall x (30*d) ⊆ V) (θ t : ℝ) :
    let Ω := fluxOmega S P d k
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let a := fun x => fluxRadialA F S x (e x)
    let b := fun x => bandMomentSlope φ η t (s x)
    let Q := fun x => c x^2 * W x
    let f := fun x => c x * √(W x * bandPsi φ η t (s x))
    let g := fun x => f x * √(b x)
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let r := fun x => 2*c x*W x*⟪gapBaseGradient S c x,e x⟫ +
      θ*Q x*⟪‖x‖⁻¹ • bandR S x,e x⟫
    let G := fun x => gapBaseGradient S (fun z => log (fluxAdjustedRadius F S P d k z)) x
    let Y := fun x => fluxIntrinsicTensor F S x (G x)
    let C := fun x => if f x = 0 then 0 else
      r x * bandPsi φ η t (s x) * b x * a x / s x
    let X₀ := fun x => f x^2 * ⟪b x • Y x,b x • G x⟫
    let Y₀ := fun x => f x^2 * ⟪b x • Y x,Z x⟫
    let L := fun x => (B * (2*√(W x * bandPsi φ η t (s x))*‖gapBaseGradient S c x‖))^2 +
      (B * (|θ*f x| * ‖x‖⁻¹))^2
    let M := fun x => (f x/s x)^2
    let E := fun x => f x^2 * ‖fluxRadiusDefect F S P d k x‖^2
    LocallyLipschitzOn S f → LocallyLipschitzOn S g →
    (∀ x ∈ S, f x ≠ 0 → x ≠ 0) → ContinuousOn Z {x ∈ S | f x ≠ 0} →
    IntegrableOn M S μ → IntegrableOn E S μ → IntegrableOn L S μ →
    IntegrableOn (fun x => f x^2 * ‖Z x‖^2) S μ →
      IntegrableOn C Ω μ ∧ IntegrableOn X₀ S μ ∧ IntegrableOn Y₀ S μ := by
  intro Ω s e a b Q f g Z r G Y C X₀ Y₀ L M E hf hg hx hZ hM hE hL hW
  have hmχ (x) (h : x ∈ S) (hn : c x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x h hn)
  have he := flux_radius_fields_ae hl hh hF hell hs hd hk hK hsel
    (f := f) (fun x h hn => hmχ x h (left_ne_zero_of_mul hn))
  have hs' := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hs'
  obtain ⟨_,_,hlip,hcomp,_⟩ := htest hχ hmχ
  obtain ⟨hmC,hmX,hmY⟩ := band_moment_annulus_measurable (F := F) (G := G)
    (s := s) hc hs hlip hcomp hw.continuousOn hf.continuousOn hZ hx θ η t he
  have hray := band_moment_rays φ η t θ c W hs hd hk hK hsel hχ hw hg
    (fun x h hn => hbuf x h (left_ne_zero_of_mul hn)) hx
  let D := fun x => 2*E x + 2*B^2*M x
  have hi : IntegrableOn D S μ := (hE.const_mul 2).add (hM.const_mul (2*B^2))
  have hpt : ∀ᵐ x ∂(μ).restrict S,
      (x ∈ Ω → ‖C x‖ ≤ 3*η^2*M x + 1/4*L x) ∧ ‖X₀ x‖ ≤ 1/l*D x ∧ ‖Y₀ x‖ ≤ D x + f x^2*‖Z x‖^2 := by
    filter_upwards [ae_restrict_mem (measurableSet_gap_surface hs),hray,he] with x h hr he'
    by_cases hn : f x = 0
    · simp only [C,X₀,Y₀,hn,ite_true,zero_pow (by decide : 2 ≠ 0),zero_mul,norm_zero]
      unfold D E M L
      refine ⟨fun _ => ?_,?_,?_⟩ <;> positivity
    obtain ⟨hb,hb'⟩ := band_moment_slope hc hm h₀ h₁ hη.1 t (s x)
    have hb₀ : 0 ≤ b x := (half_pos hη.1).le.trans hb
    have hu' := hu h
    let n := gapBaseNormal S x x
    have hν : ‖n‖ = 1 := norm_gapBaseNormal hs h
    have ha := (band_moment_inverse (F := F) (P := P) (d := d) (k := k)
      hs h hl hB (b x) (hF _ hu' n (norm_ne_zero_iff.mp (hν.trans_ne one_ne_zero)))
      (hh x hu') (hell x hu' n hν) (hP x h) (fun h => ⟨(hr h hn).1,(hr h hn).2.1⟩)).1
    have hs₀ : 0 < s x := (he' hn).1
    let p := Ω.indicator (fun y => (a y / s y) • e y) x
    have hp : ‖p‖ ≤ B/s x := by
      unfold p
      by_cases ho : x ∈ Ω
      · rw [indicator_of_mem ho,norm_smul,(hr ho hn).1,mul_one,
          Real.norm_of_nonneg (div_nonneg (hl.le.trans (ha ho).1) hs₀.le)]
        exact div_le_div_of_nonneg_right (ha ho).2 hs₀.le
      rw [indicator_of_notMem ho,norm_zero]
      exact div_nonneg ((one_div_pos.mpr hl).le.trans hB) hs₀.le
    have hG : l*‖G x‖^2 ≤ ⟪Y x,G x⟫ := by
      rw [show Y x = fluxTensor F x n (G x) from rfl,fluxTensor,InnerProductSpace.toDual_symm_apply]
      apply hell x hu' n hν
      unfold G gapBaseGradient
      rw [NormedSpace.normalize_eq_self_of_norm_eq_one hν]
      exact tube_proj_tangent hν _
    have hb₁ : |b x| ≤ 1 := (abs_of_nonneg hb₀).le.trans (hb'.trans hη.2)
    refine ⟨?_,band_moment_annulus_bounds (Z := Z x) (f x) hl hb₁ hG hp⟩
    intro ho
    unfold C
    rw [Real.norm_eq_abs,ite_eq_right hn]
    exact band_moment_annulus_remainder (c := c) (e := e x) (a := a x)
        (W x) (bandPsi φ η t (s x)) (s x) θ hs h (hx x h hn) hb₀ hb' (hr ho hn).1
        (hl.le.trans (ha ho).1) (ha ho).2 hn
  have hsub : Ω ⊆ S := fun _ h => h.1
  have hΩ : MeasurableSet Ω := measurableSet_fluxOmega hs hsel.1
  have hν := Measure.restrict_mono hsub (le_refl μ)
  refine ⟨(IntegrableOn.mono_set (show IntegrableOn (fun x => 3*η^2*M x + 1/4*L x) S μ from
    (hM.const_mul (3*η^2)).add (hL.const_mul (1/4:ℝ))) hsub).mono'
    (hmC.aestronglyMeasurable.mono_measure hν) ?_,
    (hi.const_mul (1/l)).mono' hmX.aestronglyMeasurable (hpt.mono fun _ h => h.2.1),
    (hi.add hW).mono' hmY.aestronglyMeasurable (hpt.mono fun _ h => h.2.2)⟩
  filter_upwards [ae_restrict_mem hΩ,ae_restrict_of_ae_restrict_of_subset hsub hpt]
    with x h h' using h'.1 h

end RemovableSingularityLean.Weights
