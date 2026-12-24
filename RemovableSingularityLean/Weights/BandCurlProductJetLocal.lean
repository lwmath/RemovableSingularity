/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlProductJetRow
public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.LocalGeometry.SVArea
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of the normal constraint and of the flux on a chart

§7. Use the same defining function in the normal and the
coefficient derivative. Evenness identifies the Hessian with the
tensor used by the divergence equation.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open MeasureTheory Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "B" => EuclideanSpace.basisFun (Fin 3) ℝ

theorem band_curl_product_jet_local {S O : Set E3} {F : E3 → E3 → ℝ} {g : E3 → ℝ}
    {N Y : E3 → E3} {L M : Fin 3 → E3 → E3}
    (hs : embedded_surface S) (ho : IsOpen O) (hn : ∀ x ∈ S, ‖N x‖ = 1)
    (hh : ∀ x ∈ S, ∀ z (c : ℝ), F x (c • z) = |c| * F x z)
    (hg : ∀ x ∈ O, defines_surface_at 2 g S x ∧
      ContDiffAt ℝ 3 (Function.uncurry F) (x,gapLocalNormal g x))
    (hN : EqOn N (gapLocalNormal g) (S ∩ O)) (ht : ∀ x ∈ S, ⟪N x,Y x⟫ = 0) :
    let Z := fun x => svAreaFactor • fluxIntrinsicTensor F S x (Y x)
    let test := fun (V : E3 → E3) (D : Fin 3 → E3 → E3) =>
      ∀ i (v : E3) (a : E3 → ℝ), ContDiff ℝ 1 a → HasCompactSupport a → tsupport a ⊆ O →
        let f := fun x => bandCurlPair (N x) v (V x i • gradient a x + a x • D i x)
        IntegrableOn f S μ ∧ (∫ x in S, f x ∂μ) = 0
    test Y L → test Z M →
    ∀ᵐ x ∂(μ).restrict (S ∩ O), ∀ e a b : E3, ⟪N x,e⟫ = 0 →
      (∀ i, a i = ⟪L i x,e⟫) → (∀ i, b i = ⟪M i x,e⟫) →
      let h := fderiv ℝ (gapLocalNormal g) x e
      ⟪N x,a⟫ = -⟪h,Y x⟫ ∧ b = svAreaFactor • (fluxIntrinsicTensor F S x a +
        (toDual ℝ E3).symm (fderiv ℝ (joP F) (x,N x) (e,h) (Y x))) := by
  intro Z test hY hZ
  let n := gapLocalNormal g
  let q := fun x => (x,n x)
  let P := joP F ∘ q
  let U := (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)
  let row := fun i => svAreaFactor •
    (ContinuousLinearMap.compL ℝ E3 (E3 →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ (B i)))
  have hS := measurableSet_gap_surface hs
  have hc (x) (hx : x ∈ O) : ContDiffAt ℝ 1 n x :=
    (gap_local_normal_eventually (hg x hx).1).self_of_nhds.1
  have hp (x) (hx : x ∈ O) : ContDiffAt ℝ 1 (joP F) (q x) :=
    (white_coefficients_smooth (hg x hx).2).fst
  have hP (x) (hx : x ∈ O) : ContDiffAt ℝ 1 P x :=
    (hp x hx).comp x (contDiffAt_id.prodMk (hc x hx))
  have h₀ := band_curl_product_jet_row (P := U ∘ n) (z := fun _ => 0) (M := fun _ => 0)
    hS ho hn (fun x hx => U.contDiff.contDiffAt.comp x (hc x hx))
    (fun x hx => by
      change 0 = ⟪gapLocalNormal g x,Y x⟫
      rw [← hN hx,ht x hx.1])
    hY (fun _ _ _ _ _ => by simp)
  have he (v : E3) (i : Fin 3) : v i = ⟪v,B i⟫ := by
    rw [real_inner_comm,← (B).repr_apply_apply,EuclideanSpace.basisFun_repr]
  have h₁ (i : Fin 3) := band_curl_product_jet_row (P := row i ∘ P)
    (z := fun x => Z x i) (M := M i) hS ho hn
    (fun x hx => (row i).contDiff.contDiffAt.comp x (hP x hx))
    (fun x hx => by
      rw [he]
      unfold Z
      rw [real_inner_smul_left,flux_intrinsic_tensor_eq hs hx.1 (hg x hx.2).1 (hh x hx.1),
        fluxTensor,toDual_symm_apply]
      rfl) hY (hZ i)
  filter_upwards [h₀,ae_all_iff.mpr h₁,ae_restrict_mem (hS.inter ho.measurableSet)]
    with x h₀' h₁' hx
  intro e a b hen ha hb h
  have hd := (hc x hx.2).differentiableAt one_ne_zero
  have hd' := U.hasFDerivAt.comp x hd.hasFDerivAt
  have hq := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hd.hasFDerivAt
  have hD := ((hp x hx.2).differentiableAt one_ne_zero).hasFDerivAt.comp x hq
  constructor
  · have eq := h₀' e a hen ha
    rw [inner_zero_left,hd'.fderiv] at eq
    rw [hN hx]
    exact eq_neg_of_add_eq_zero_left eq.symm
  ext i
  have hD' := (row i).hasFDerivAt.comp x hD
  have eq := h₁' i e a hen ha
  have hrow : fderiv ℝ (row i ∘ P) x e = row i (fderiv ℝ (joP F) (x,n x) (e,h)) :=
    DFunLike.congr_fun hD'.fderiv e
  rw [hb,eq,hrow,he,real_inner_smul_left,inner_add_left,
    flux_intrinsic_tensor_eq hs hx.1 (hg x hx.2).1 (hh x hx.1),fluxTensor,
    toDual_symm_apply,toDual_symm_apply,hN hx,mul_add]
  rfl

end RemovableSingularityLean.Weights
