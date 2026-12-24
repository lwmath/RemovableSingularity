/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlEnergyFrame
public import RemovableSingularityLean.Weights.BandCurlEnergyColumn
public import RemovableSingularityLean.Weights.BandCurlEnergyEstimate
public import RemovableSingularityLean.Weights.BandMomentJacobianFrame
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pointwise energy of the differentiated annular flux

§7. The two derivatives come from the same cutoff field.
The signed sum is the one in the integrated Jacobian estimate.
Its coefficient and the reserved coercivity are constant over the
annulus and independent of the frame and surface.
-/

public section

namespace RemovableSingularityLean.Weights

open Set LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

private theorem band_curl_energy_radius {S V W P : Set E3} {H d k : ℝ} {x n : E3}
    {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ} {g : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S ∩ V)
    (hsel : FluxTurnSelection S V W H d k P A T)
    (hg : defines_surface_at 2 g S x) (hN : n = gapLocalNormal g x) :
    let s := fluxRadius S P d k x
    0 ≤ s ∧ s ≤ 4 ∧ ∀ w : E3, ⟪n,w⟫ = 0 → ‖w‖ = 1 →
      s * ‖fderiv ℝ (gapLocalNormal g) x w‖ ≤ 4 := by
  intro s
  obtain ⟨_,_,_,_,_,_,_,_,_,hscale,_⟩ := hsel
  obtain ⟨hp,hu,_,_,_,hb,_⟩ := (hscale (1/4) (by constructor <;> norm_num)).2 x hx
  have h := hb x hx.1 ((intrinsicEDist_self hx.1).trans_le bot_le)
  change 0 < 1 / 4 * s at hp
  change 1 / 4 * s ≤ 1 at hu
  change 1 / 4 * s * gapBaseCurvature S x ≤ 1 at h
  refine ⟨by linarith only [hp],by linarith only [hu],?_⟩
  intro w ht hw
  rw [hN] at ht
  linarith only [h,mul_le_mul_of_nonneg_left (flux_normal_bound hs hx.1 hg ht hw) hp.le]

theorem band_curl_energy {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K) :
    ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
      ∀ {S V W P : Set E3} {H d k d' E : ℝ} {A : E3 → ℝ × ℝ → E3 × E3}
        {T : E3 → ℝ → ℝ} {F : E3 → E3 → ℝ} {g : E3 → ℝ}
        {x n e b Y a z a' z' : E3} {L M : Fin 3 → E3},
      embedded_surface S → x ∈ S ∩ V → FluxTurnSelection S V W H d k P A T →
      defines_surface_at 2 g S x → n = gapLocalNormal g x →
      tubeCross e b = n → ‖n‖ = 1 → ‖e‖ = 1 → ‖b‖ = 1 → ⟪e,b⟫ = 0 →
      ContDiffAt ℝ 3 (Function.uncurry F) (x,n) →
      (∀ w (t : ℝ), F x (t • w) = |t| * F x w) →
      (∀ w, ⟪n,w⟫ = 0 → ν * ‖w‖^2 ≤ joP F (x,n) w w) →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ K →
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ K →
      (∀ w u v : E3, ⟪n,w⟫ = 0 → (∀ i, u i = ⟪L i,w⟫) → (∀ i, v i = ⟪M i,w⟫) →
        let h := fderiv ℝ (gapLocalNormal g) x w
        ⟪n,u⟫ = -⟪h,Y⟫ ∧ v = svAreaFactor • (fluxIntrinsicTensor F S x u +
          (toDual ℝ E3).symm (fderiv ℝ (joP F) (x,n) (w,h) Y))) →
      (∀ i, a i = ⟪L i,e⟫) → (∀ i, z i = ⟪L i,b⟫) →
      (∀ i, a' i = ⟪M i,e⟫) → (∀ i, z' i = ⟪M i,b⟫) →
      |⟪a,b⟫ - ⟪z,e⟫| = E → ⟪a',e⟫ + ⟪z',b⟫ = -svAreaFactor*d' →
      let s := fluxRadius S P d k x
      let B := ∑ i : Fin 3, n (i+2) * bandCurlPair n (L i) (L (i+1))
      let D := ∑ i : Fin 3, ‖svProj n (L i)‖^2
      let D' := ∑ i : Fin 3, ‖svProj n (M i)‖^2
      s^2*D' ≤ C*(s^2*(d'^2+E^2)+‖Y‖^2) + Λ*(4*ν^2*K*(s^2*B) - ν^3/2*(s^2*D)) := by
  obtain ⟨C,Λ,hC,hΛ,hest⟩ := band_curl_energy_estimate hν hK svAreaFactor_pos
  refine ⟨C,Λ,hC,hΛ,?_⟩
  intro S V W P H d k d' E A T F g x n e b Y a z a' z' L M
    hs hx hsel hg hN ho hn he hb ht hF hh hell h₂ h₃ hjet ha hz ha' hz' hE hd
  have hP : ‖joP F (x,n)‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK.le fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hF h₂ u v
  have hD (p : E3 × E3) : ‖fderiv ℝ (joP F) (x,n) p‖ ≤ K * ‖p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [Real.norm_eq_abs]
    exact joP_deriv_bound hF h₃ p u v
  obtain ⟨hs₀,hs₁,hnorm⟩ := band_curl_energy_radius hs hx hsel hg hN
  obtain ⟨hne,hnb⟩ := band_curl_energy_tangent ho
  obtain ⟨hua,hva⟩ := hjet e a a' hne ha ha'
  obtain ⟨huz,hvz⟩ := hjet b z z' hnb hz hz'
  rw [flux_intrinsic_tensor_eq hs hx.1 hg hh,← hN] at hva hvz
  obtain ⟨hu,ha₀,r,hr,hr'⟩ := band_curl_energy_column hs₀ hs₁ hK he (hnorm e hne he)
    hP hD hua hva
  obtain ⟨hv,hz₀,t,ht',ht₀⟩ := band_curl_energy_column hs₀ hs₁ hK hb (hnorm b hnb hb)
    hP hD huz hvz
  rw [hr,ht'] at hd
  have hf := band_curl_energy_frame hν hK ho hn he hb ht hP
    (fun w => (joP_radial hF hh w).1) hell a z
  rw [← sq_abs (⟪a,b⟫-⟪z,e⟫),hE] at hf
  dsimp only
  rw [band_moment_derivative_frame ho hn he hb ht ha hz,
    band_moment_derivative_frame ho hn he hb ht ha' hz',band_moment_jacobian_frame ho ha hz]
  exact hest hd hr' ht₀ hu hv ha₀ hz₀ hf

end RemovableSingularityLean.Weights
