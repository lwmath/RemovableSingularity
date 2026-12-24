/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlProductJetZero
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# A smooth row acting on the weak derivatives of three components

§7. Multiply the common test by the entries of the row and
subtract the scalar test for its value. This determines all tangent
components of the derivative on the same set of full measure.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "B" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem band_curl_product_jet_basis (V : E3) (Q : E3 →L[ℝ] ℝ) :
    (∑ i, V i * Q (B i)) = Q V := by
  have he := congrArg Q ((B).sum_repr V)
  simpa only [map_sum,map_smul,smul_eq_mul,EuclideanSpace.basisFun_repr] using he

theorem band_curl_product_jet_row {S O : Set E3} {N Y M : E3 → E3} {z : E3 → ℝ}
    {L : Fin 3 → E3 → E3} {P : E3 → E3 →L[ℝ] ℝ}
    (hs : MeasurableSet S) (ho : IsOpen O) (hn : ∀ x ∈ S, ‖N x‖ = 1)
    (hP : ∀ x ∈ O, ContDiffAt ℝ 1 P x) (he : ∀ x ∈ S ∩ O, z x = P x (Y x))
    (hY : ∀ i (v : E3) (a : E3 → ℝ), ContDiff ℝ 1 a → HasCompactSupport a → tsupport a ⊆ O →
      let f := fun x => bandCurlPair (N x) v (Y x i • gradient a x + a x • L i x)
      IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) = 0)
    (hz : ∀ (v : E3) (a : E3 → ℝ), ContDiff ℝ 1 a → HasCompactSupport a → tsupport a ⊆ O →
      let f := fun x => bandCurlPair (N x) v (z x • gradient a x + a x • M x)
      IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) = 0) :
    ∀ᵐ x ∂(μ).restrict (S ∩ O), ∀ e a : E3, ⟪N x,e⟫ = 0 → (∀ i, a i = ⟪L i x,e⟫) →
      ⟪M x,e⟫ = P x a + fderiv ℝ P x e (Y x) := by
  let p := fun i x => P x (B i)
  let A := fun i x => Y x i • gradient (p i) x + p i x • L i x
  let G := fun x => (∑ i, A i x) - M x
  have hp (i) (x) (hx : x ∈ O) : ContDiffAt ℝ 1 (p i) x :=
    (hP x hx).clm_apply contDiffAt_const
  have hG : ∀ᵐ x ∂(μ).restrict (S ∩ O), ∀ e : E3, ⟪N x,e⟫ = 0 → ⟪G x,e⟫ = 0 := by
    refine band_curl_product_jet_zero hs ho hn ?_
    intro v φ hφ hk ht
    let T := fun i x => bandCurlPair (N x) v
      (Y x i • gradient (φ * p i) x + (φ * p i) x • L i x)
    let t := fun x => bandCurlPair (N x) v (z x • gradient φ x + φ x • M x)
    have hT (i) : IntegrableOn (T i) S μ ∧ (∫ x in S, T i x ∂μ) = 0 := by
      have ht' : tsupport (φ * p i) ⊆ tsupport φ := tsupport_mul_subset_left
      refine hY i v _ ?_ (IsCompact.of_isClosed_subset hk (isClosed_tsupport _) ht') (ht'.trans ht)
      refine contDiff_iff_contDiffAt.mpr fun x => ?_
      by_cases hx : x ∈ tsupport (φ * p i)
      · exact hφ.contDiffAt.mul (hp i x (ht (ht' hx)))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
    obtain ⟨hi,h₀⟩ := hz v φ hφ hk ht
    have hu : IntegrableOn (fun x => ∑ i, T i x) S μ :=
      integrable_finsetSum _ (fun i _ => (hT i).1)
    have heq : EqOn (fun x => φ x * bandCurlPair (N x) v (G x))
        (fun x => (∑ i, T i x) - t x) S := by
      intro x hx
      by_cases hx' : x ∈ tsupport φ
      · have hv (i) : T i x = Y x i * P x (B i) * bandCurlPair (N x) v (gradient φ x) +
            φ x * bandCurlPair (N x) v (A i x) := by
          have hd : gradient (φ * p i) x =
              φ x • gradient (p i) x + p i x • gradient φ x := by
            rw [gradient,gradient,gradient,fderiv_mul (hφ.differentiable one_ne_zero x)
              ((hp i x (ht hx')).differentiableAt one_ne_zero),map_add,map_smul,map_smul]
          unfold T A
          rw [hd,Pi.mul_apply]
          simp only [map_add,map_smul,smul_eq_mul,p]
          ring
        simp only [hv,G,t,map_sub,map_sum,map_add,map_smul,smul_eq_mul,
          Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,band_curl_product_jet_basis,
          he x ⟨hx,ht hx'⟩]
        ring
      have hh (i) : x ∉ tsupport (φ * p i) := fun h =>
        hx' (tsupport_mul_subset_left (f := φ) (g := p i) h)
      simp [T,t,gradient,fderiv_of_notMem_tsupport ℝ hx',fun i =>
        fderiv_of_notMem_tsupport ℝ (hh i),image_eq_zero_of_notMem_tsupport hx']
    refine ⟨(hu.sub hi).congr_fun heq.symm hs,(setIntegral_congr_fun hs heq).trans ?_⟩
    rw [integral_sub hu hi,integral_finsetSum _ (fun i _ => (hT i).1)]
    simp only [fun i => (hT i).2,Finset.sum_const_zero]
    exact sub_eq_zero.mpr h₀.symm
  filter_upwards [hG,ae_restrict_mem (hs.inter ho.measurableSet)] with x hx hx'
  intro e a he' ha
  have hder (i) : fderiv ℝ (p i) x e = fderiv ℝ P x e (B i) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (B i)).hasFDerivAt.comp x
      ((hP x hx'.2).differentiableAt one_ne_zero).hasFDerivAt
    exact DFunLike.congr_fun h.fderiv e
  have h := hx e he'
  simp only [G,A,p,inner_sub_left,sum_inner,inner_add_left,real_inner_smul_left,
    inner_gradient_left,← ha] at h
  have hh (i) : fderiv ℝ (fun y => P y (B i)) x e = fderiv ℝ P x e (B i) := hder i
  simp only [hh,Finset.sum_add_distrib,band_curl_product_jet_basis,
    mul_comm (P x _) (a _)] at h
  exact (sub_eq_zero.mp h).symm.trans (add_comm _ _)

end RemovableSingularityLean.Weights
