/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentSigns
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.IntrinsicFlux.FluxPhase
import RemovableSingularityLean.IntrinsicFlux.FluxRadialVector
import Mathlib.Tactic.Ring

/-!
# Inverting the radial flux on the tangent plane

§7. In the oriented frame the inverse image of the
radial vector is the first frame vector minus a multiple of the
second, with the factor b/s. On the cores the inverse image is zero.
The ellipticity bound applies to the difference with X in both cases.
-/

public section

namespace RemovableSingularityLean.Weights

open InnerProductSpace NormedSpace Real IntrinsicFlux OneSidedCurvature LocalGeometry
open RemovalCriteria Set
open scoped RealInnerProductSpace ContDiff

theorem band_moment_inverse {S P : Set E3} {F : E3 → E3 → ℝ} {x : E3}
    {d k l K : ℝ} (hs : embedded_surface S) (hx : x ∈ S)
    (hl : 0 < l) (hK : 1/l ≤ K) (b : ℝ) :
    let Ω := fluxOmega S P d k
    let s := fluxRadius S P d k x
    let e := fluxDirection S (fluxRadius S P d k) x
    let n := gapBaseNormal S x x
    let a := fluxRadialA F S x e
    let G := gapBaseGradient S (fun y => log (fluxAdjustedRadius F S P d k y)) x
    let X := b • G
    let R := b • fluxIntrinsicTensor F S x G
    let p := b • Ω.indicator (fun _ => (a / s) • e) x
    let J := Ω.indicator (fun _ => b^2 * a / s^2) x
    ContDiffAt ℝ 3 (Function.uncurry F) (x,n) →
    (∀ z (t : ℝ), F x (t • z) = |t| * F x z) →
    (∀ w, ⟪n,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ joP F (x,n) w w) →
    ‖joP F (x,n)‖ ≤ K →
    (x ∈ Ω → ‖e‖ = 1 ∧ ⟪n,e⟫ = 0) →
      (x ∈ Ω → l ≤ a ∧ a ≤ K) ∧
      ∃ v : E3, ⟪p,v⟫ = J ∧ ⟪R,v⟫ = ⟪p,X⟫ ∧
        ‖v‖^2 ≤ K*J ∧ ‖X-v‖^2 ≤ K*⟪R-p,X-v⟫ := by
  intro Ω s e n a G X R p J hF hh hell hM he
  have hn : ‖n‖ = 1 := norm_gapBaseNormal hs hx
  have hX : ⟪n,X⟫ = 0 := by
    rw [real_inner_smul_right]
    suffices ⟪n,G⟫ = 0 by rw [this,mul_zero]
    unfold G gapBaseGradient
    rw [normalize_eq_self_of_norm_eq_one hn]
    exact tube_proj_tangent hn _
  have hR : fluxTensor F x n X = R := by
    simp only [X,R,fluxIntrinsicTensor,fluxTensor,map_smul,n]
  have hbound (w : E3) (hw : ⟪n,w⟫ = 0) :
      ‖w‖^2 ≤ K * ⟪fluxTensor F x n w,w⟫ := by
    rw [fluxTensor,toDual_symm_apply]
    have h := hell w hw
    calc
      _ = 1/l * (l * ‖w‖^2) := by
        rw [← mul_assoc,one_div,inv_mul_cancel₀ hl.ne',one_mul]
      _ ≤ _ := mul_le_mul hK h (mul_nonneg hl.le (sq_nonneg _))
        ((one_div_pos.mpr hl).le.trans hK)
  suffices hh' : (x ∈ Ω → l ≤ a ∧ a ≤ K) ∧
      ∃ v, ⟪n,v⟫ = 0 ∧ fluxTensor F x n v = p ∧ ⟪p,v⟫ = J by
    obtain ⟨ha,v,ht,hv,hj⟩ := hh'
    refine ⟨ha,v,hj,?_,?_,?_⟩
    · rw [← hR,← hv,fluxTensor,fluxTensor,toDual_symm_apply,toDual_symm_apply]
      exact joP_symmetric hF X v
    · rw [← hj,← hv]
      exact hbound v ht
    · rw [← hR,← hv,← show fluxTensor F x n (X-v) =
          fluxTensor F x n X - fluxTensor F x n v by simp only [fluxTensor,map_sub]]
      exact hbound _ (by rw [inner_sub_right,hX,ht,sub_zero])
  by_cases ho : x ∈ Ω
  · obtain ⟨hu,ht⟩ := he ho
    obtain ⟨hE,hperp⟩ := flux_oriented_frame hn hu ht
    let H := frameHessian (F x) n (fluxOrientedFrame n e)
    obtain ⟨hp,hq⟩ := higher_frame_elliptic hF hell hM hE hperp
    obtain ⟨_,h₁,_,h₂,h₃,_⟩ := flux_phase_derivatives hl hp hq 0
    have hh₁ : l ≤ H 1 1 := by simpa [fluxRotD,frameQuadratic] using h₁
    have ha : l ≤ a ∧ a ≤ K := by
      simpa [a,fluxRadialA,n,fluxRotD,frameQuadratic] using And.intro h₂ h₃
    let w := e - (H 0 1 / H 1 1) • tubeCross n e
    have hw : fluxTensor F x n w = a • e :=
      flux_radial_vector hn hu ht hF hh (hl.trans_le hh₁)
    have horth : ⟪e,tubeCross n e⟫ = 0 :=
      (orthonormal_iff_ite.mp hE 0 1).trans (ite_eq_right zero_ne_one)
    have htw : ⟪n,tubeCross n e⟫ = 0 := hperp 1
    have hw' : ⟪e,w⟫ = 1 := by
      rw [inner_sub_right,real_inner_smul_right,horth,mul_zero,sub_zero,
        real_inner_self_eq_norm_sq,hu,one_pow]
    refine ⟨fun _ => ha,(b/s) • w,?_,?_,?_⟩
    · rw [real_inner_smul_right,inner_sub_right,ht,real_inner_smul_right,htw,
        mul_zero,sub_zero,mul_zero]
    · have hlin : fluxTensor F x n ((b/s) • w) = (b/s) • fluxTensor F x n w := by
        simp only [fluxTensor,map_smul]
      rw [hlin,hw,smul_smul]
      unfold p
      rw [indicator_of_mem ho,smul_smul,show b/s*a = b*(a/s) by ring]
    · unfold p J
      rw [indicator_of_mem ho,indicator_of_mem ho,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_right,hw']
      ring
  refine ⟨fun h => (ho h).elim,0,inner_zero_right _,?_,?_⟩
  · simp [p,indicator_of_notMem ho,fluxTensor]
  simp [J,indicator_of_notMem ho]

end RemovableSingularityLean.Weights
