/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentDivCurl
public import RemovableSingularityLean.Weights.BandMomentJacobian
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Local gradient estimate on the planar chart

§7. Apply this to the two components of a compactly
localized field in orthonormal coordinates. The Jacobian coefficient
is uniform in the chart, so cancellation works even for variable
principal coefficients. Derivatives of coefficients and cutoffs
belong to the lower order terms in the divergence and curl.
-/

public section

namespace RemovableSingularityLean.Weights

open MeasureTheory
open scoped NNReal ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => fderiv ℝ

theorem band_moment_gradient {f g : Plane → ℝ} {C L : ℝ≥0}
    (hf : LipschitzWith C f) (hg : LipschitzWith L g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g)
    {ν K : ℝ} (hν : 0 < ν) (hK : 0 < K)
    {A : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ᵐ x, x ∈ tsupport f ∪ tsupport g →
      (∀ i j, |A x i j| ≤ K) ∧ (∀ w : Plane, ν * ‖w‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * w i * w j))
    (u v : Plane) :
    let p := fun x => D f x u
    let q := fun x => D f x v
    let r := fun x => D g x u
    let t := fun x => D g x v
    let T := fun x => A x 0 0*p x + A x 0 1*r x + (A x 1 0*q x + A x 1 1*t x)
    let U := fun x => q x - r x
    let G := fun x => p x^2 + q x^2 + r x^2 + t x^2
    let W := fun x => 2*T x^2 + 3*K^2*U x^2
    Integrable W volume → Integrable G volume ∧
      ν^3 * (∫ x, G x) ≤ 2*K * (∫ x, W x) := by
  intro p q r t T U G W hi
  obtain ⟨hp,hp'⟩ := band_moment_derivative_lp hf hf' u
  obtain ⟨hq,hq'⟩ := band_moment_derivative_lp hf hf' v
  obtain ⟨hr,hr'⟩ := band_moment_derivative_lp hg hg' u
  obtain ⟨ht,ht'⟩ := band_moment_derivative_lp hg hg' v
  have hG : Integrable G volume := by
    simp only [G,sq]
    exact (((hp.mul_of_top_left hp').add (hq.mul_of_top_left hq')).add
      (hr.mul_of_top_left hr')).add (ht.mul_of_top_left ht')
  let J := fun x => p x*t x - q x*r x
  have hJ : Integrable J volume :=
    (hp.mul_of_top_left ht').sub (hq.mul_of_top_left hr')
  have hz : (∫ x, J x) = 0 := band_moment_jacobian hf hg hf' hg' u v
  have h : (∫ x, ν^3 * G x + 4*ν^2*K * J x) ≤ ∫ x, 2*K * W x := by
    apply integral_mono_ae ((hG.const_mul _).add (hJ.const_mul _)) (hi.const_mul _)
    filter_upwards [ha] with x hx
    by_cases hs : x ∈ tsupport f ∪ tsupport g
    · exact band_moment_div_curl hν hK (hx hs).1 (hx hs).2 (p x) (q x) (r x) (t x)
    have h₁ : x ∉ tsupport f := fun h => hs (Or.inl h)
    have h₂ : x ∉ tsupport g := fun h => hs (Or.inr h)
    simp [G,J,W,T,U,p,q,r,t,fderiv_of_notMem_tsupport ℝ h₁,
      fderiv_of_notMem_tsupport ℝ h₂]
  rw [integral_add (hG.const_mul _) (hJ.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,hz,mul_zero,add_zero] at h
  exact ⟨hG,h⟩

end RemovableSingularityLean.Weights
