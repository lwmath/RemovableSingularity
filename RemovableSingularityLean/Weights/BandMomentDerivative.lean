/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentSlope
public import RemovableSingularityLean.Weights.BandRaise
public import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedRadius
import RemovableSingularityLean.Weights.BandRetract
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Differentiating the discontinuous test inside a cell

§7. Use the actual logarithmic weight and radial bias.
Differentiate along the retraction of a line with initial velocity P Y.
Only the logarithm of the corrected radius is differentiated.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace Real Filter IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped RealInnerProductSpace ContDiff Topology

private theorem band_moment_product {c w ψ : ℝ} (hw : 0 < w) (hψ : 0 < ψ)
    (a L D G R θ b : ℝ) :
    let f := c*√(w*ψ)
    ((D*c + c*D)*w + c^2*(L*w))*a + (c^2*w)*(a*(-b)*G) =
      a/ψ * (f^2*((L-θ*R)-b*G) + f*(2*√(w*ψ)*D + θ*f*R)) := by
  intro f
  apply mul_left_cancel₀ hψ.ne'
  rw [← mul_assoc ψ (a/ψ),mul_div_cancel₀ _ hψ.ne']
  unfold f
  linear_combination (-a*c^2*L + a*c^2*b*G - 2*a*c*D) * (sq_sqrt (mul_pos hw hψ).le)

private theorem band_moment_direction {φ : ℝ → ℝ} {S : Set E3} {χ W r : E3 → ℝ}
    (hc : ContDiff ℝ ∞ φ) (η t : ℝ) {x v : E3}
    (hs : embedded_surface S) (hx : x ∈ S) (hx' : 0 < ‖x‖)
    (hv : ⟪gapBaseNormal S x x,v⟫ = 0)
    (hχ : DifferentiableWithinAt ℝ χ S x) (hW : DifferentiableWithinAt ℝ W S x)
    (hw : 0 < W x) (hr : DifferentiableWithinAt ℝ (fun y => log (r y)) S x) :
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t (r x)
    let L := gapBaseGradient S (fun y => log (W y)) x
    let G := gapBaseGradient S (fun y => log (r y)) x
    let D := gapBaseGradient S χ x
    let g := fun y => χ y^2 * W y * ψ (r y)
    ⟪gapBaseGradient S g x,v⟫ =
      ((⟪D,v⟫*χ x + χ x*⟪D,v⟫)*W x + χ x^2*(⟪L,v⟫*W x))*ψ (r x) +
        χ x^2*W x*(ψ (r x)*(-b)*⟪G,v⟫) := by
  intro ψ b L G D g
  obtain ⟨p,hpx,_,hm,_,hdp⟩ := band_retract hs hx hx'
  let j := fun z : ℝ => x + z • v
  let γ := p ∘ j
  have hj : HasDerivAt j v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hj₀ : j 0 = x := by simp [j]
  have hγ : γ 0 = x := by rw [show γ 0 = p (j 0) from rfl,hj₀,hpx]
  have hm' : ∀ᶠ z in 𝓝 0, γ z ∈ S := by
    have hj' : Tendsto j (𝓝 0) (𝓝 x) := hj₀ ▸ hj.continuousAt
    exact hj'.eventually hm
  have hd : HasDerivAt γ v 0 := by
    have hu := hdp.comp_hasDerivAt_of_eq 0 hj hj₀.symm
    have he : svProj (gapBaseNormal S x x) v = v := by
      change v - ⟪gapBaseNormal S x x,v⟫ • gapBaseNormal S x x = v
      rw [hv,zero_smul,sub_zero]
    rw [he] at hu
    exact hu
  have h (u : E3 → ℝ) (hu : DifferentiableWithinAt ℝ u S x) :
      HasDerivAt (u ∘ γ) ⟪gapBaseGradient S u x,v⟫ 0 := by
    rw [gapBaseGradient,gapTangentialGradient,NormedSpace.normalize_eq_self_of_norm_eq_one
      (norm_gapBaseNormal hs hx),inner_sub_left,real_inner_smul_left,hv,mul_zero,
      sub_zero,inner_gradientWithin_left]
    rw [← hγ] at hu ⊢
    exact hu.hasFDerivWithinAt.comp_hasDerivAt 0 hd hm'
  have hu := (band_psi_deriv hc η t (log (r x))).exp
  have hψ (z : ℝ) : 0 < ψ z := exp_pos _
  have hid (z : ℝ) : ψ (exp (log z)) = ψ z := by simp only [ψ,bandPsi,log_exp]
  have hb : -(η/2) * (1 + φ (η/32 * (log (r x) - log t))) = -b := by
    rw [neg_mul];rfl
  change HasDerivAt (fun z => exp (log (ψ (exp z)))) (exp (log (ψ (exp (log (r x))))) * _)
    (log (r x)) at hu
  simp only [exp_log (hψ _),hid,hb] at hu
  have hu' : DifferentiableWithinAt ℝ (fun y => ψ (r y)) S x := by
    simpa only [Function.comp_def,hid] using hu.differentiableAt.comp_differentiableWithinAt x hr
  have hg : DifferentiableWithinAt ℝ g S x := ((hχ.pow 2).mul hW).mul hu'
  have h₀ : HasDerivAt (fun z => ψ (r (γ z))) (ψ (r x)*(-b)*⟪G,v⟫) 0 := by
    have he := h _ hr
    have hu₀ : HasDerivAt (fun z => ψ (exp z)) (ψ (r x)*(-b)) (log (r (γ 0))) := by
      rw [hγ]
      exact hu
    simpa only [Function.comp_def,hid] using hu₀.comp 0 he
  have hw₀ := h W hW
  have hw' : 0 < (W ∘ γ) 0 := by rwa [Function.comp_apply,hγ]
  have hder := (hw₀.log hw'.ne').unique (h _ (hW.log hw.ne'))
  rw [Function.comp_apply,hγ] at hder
  have hp := (((h χ hχ).mul (h χ hχ)).mul hw₀).mul h₀
  simp only [Pi.mul_apply,Function.comp_apply,hγ,(div_eq_iff hw.ne').mp hder] at hp
  have hfinal := h g hg
  simp only [g,sq,Function.comp_def] at hfinal hp ⊢
  exact hfinal.unique hp

theorem band_moment_test_derivative {φ : ℝ → ℝ} {S P : Set E3} {F : E3 → E3 → ℝ}
    {χ W : E3 → ℝ} {x : E3} (hc : ContDiff ℝ ∞ φ) (η t θ d k : ℝ)
    (hs : embedded_surface S) (hx : x ∈ S) (hx' : 0 < ‖x‖)
    (hχ : DifferentiableWithinAt ℝ χ S x) (hW : DifferentiableWithinAt ℝ W S x)
    (hw : 0 < W x) (Y : E3) :
    let n := gapBaseNormal S x x
    let T := joP F (x,n)
    let s := fluxRadius S P d k x
    let r := fluxAdjustedRadius F S P d k
    let ψ := bandPsi φ η t
    let b := bandMomentSlope φ η t (r x)
    let G := gapBaseGradient S (fun y => log (r y)) x
    let Z := ‖x‖⁻¹ • bandZ S W θ x
    let f := χ x * √(W x * ψ s)
    let H := (2*√(W x * ψ s)) • gapBaseGradient S χ x + (θ*f) • (‖x‖⁻¹ • bandR S x)
    let g := fun y => χ y^2 * W y * ψ (r y)
    ContDiffAt ℝ 3 (Function.uncurry F) (x,n) →
    (∀ z (a : ℝ), F x (a • z) = |a| * F x z) →
    DifferentiableWithinAt ℝ (fun y => log (r y)) S x →
      g x = ψ (r x) / ψ s * f^2 ∧
      ⟪fluxIntrinsicTensor F S x Y,gapBaseGradient S g x⟫ =
        ψ (r x) / ψ s * (f^2*T Y (Z - b • G) + f*T Y H) := by
  intro n T s r ψ b G Z f H g hF hh hr
  let v := fluxIntrinsicTensor F S x Y
  have hv : ⟪n,v⟫ = 0 := by
    unfold v
    rw [real_inner_comm,fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
    exact (joP_radial hF hh Y).2
  have hp : 0 < ψ s := exp_pos _
  constructor
  · unfold g f
    rw [mul_pow,sq_sqrt (mul_pos hw hp).le]
    field_simp
  have he (w : E3) : T Y w = ⟪w,v⟫ := by
    unfold v
    rw [real_inner_comm,fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
  have hZ : Z = gapBaseGradient S (fun y => log (W y)) x - θ • (‖x‖⁻¹ • bandR S x) := by
    unfold Z bandZ
    rw [smul_sub,inv_smul_smul₀ hx'.ne',smul_comm (‖x‖⁻¹) θ]
  rw [real_inner_comm,band_moment_direction hc η t hs hx hx' hv hχ hW hw hr,he,he,hZ,
    inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  unfold H
  simp only [inner_add_left,real_inner_smul_left]
  exact band_moment_product (c := χ x) hw hp (ψ (r x))
    ⟪gapBaseGradient S (fun y => log (W y)) x,v⟫ ⟪gapBaseGradient S χ x,v⟫
    ⟪G,v⟫ (‖x‖⁻¹ * ⟪bandR S x,v⟫) θ b

end RemovableSingularityLean.Weights
