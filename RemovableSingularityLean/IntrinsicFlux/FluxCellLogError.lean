/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.IntrinsicFlux.FluxRatioRates
public import RemovableSingularityLean.IntrinsicFlux.FluxTensorError
import RemovableSingularityLean.IntrinsicFlux.FluxLogGradientRates
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialA
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The pointwise corrected radial field

§5. On a regular ray use the local velocity and a
local unit normal to differentiate. Both the correction and the
resulting tensor are intrinsic. The transverse connection leaves
exactly the divergence error after the radial cancellation.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_cell_log_error {F : E3 → E3 → ℝ} {l M : ℝ} {S : Set E3} {g : E3 → ℝ}
    {γ V : ℝ → E3} {t m L : ℝ} {E : Fin 2 → E3 → E3}
    (hl : 0 < l) (hs : embedded_surface S) (hg : defines_surface_at 2 g S (γ t))
    (hu : MassUnitAt S γ V t) (hm : ∀ᶠ r in 𝓝 t, γ r ∈ S)
    (hr : ∀ᶠ r in 𝓝 t, E 0 (γ r) = V r)
    (hd : ∀ i, DifferentiableAt ℝ (E i) (γ t))
    (hdiv : fluxHasDiv S (E 0) (γ t) m)
    (he : ∀ᶠ y in 𝓝[S] (γ t), Orthonormal ℝ (fun i => E i y))
    (ht : ∀ᶠ y in 𝓝[S] (γ t), ∀ i, ⟪gapLocalNormal g y,E i y⟫ = 0)
    (hE : ∀ᶠ y in 𝓝[S] (γ t), (fun i => E i y) = fluxOrientedFrame (gapLocalNormal g y) (E 0 y))
    {u Z : E3 → ℝ} (hdiff : DifferentiableAt ℝ u (γ t)) (hpos : 0 < u (γ t))
    (hgrad : gapBaseGradient S u (γ t) = E 0 (γ t))
    (hZ : ∀ᶠ y in 𝓝[S] (γ t), Z y = Real.log (u y) + fluxIntrinsicRatio F S y (E 0 y))
    (hh : ∀ᶠ y in 𝓝[S] (γ t), ∀ z (r : ℝ), F y (r • z) = |r| * F y z)
    (hf : ContDiffAt ℝ 3 (Function.uncurry F) (γ t,gapLocalNormal g (γ t)))
    (hell : ∀ w, ⟪gapLocalNormal g (γ t),w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F (γ t))) (gapLocalNormal g (γ t)) w w)
    (hM : ‖joP F (γ t,gapLocalNormal g (γ t))‖ ≤ M)
    (hb : DifferentiableAt ℝ (fluxFrameRatio F) ((γ t,gapLocalNormal g (γ t)),fun i => E i (γ t)))
    (hL : ‖D (fluxFrameRatio F) ((γ t,gapLocalNormal g (γ t)),fun i => E i (γ t))‖ ≤ L) :
    let x := γ t
    let e := E 0 x
    let R := gapBaseGradient S Z x
    DifferentiableWithinAt ℝ Z S x ∧
      ‖fluxIntrinsicTensor F S x R - (fluxRadialA F S x e / u x) • e‖ ≤
        M * (2*(L * (1 + gapBaseCurvature S x)) + |m - 1/u x| * (M/l)) := by
  intro x e R
  let n := gapLocalNormal g x
  let a := fun i => E i x
  let P := frameHessian (F x) n a
  let B := fun y => fluxFrameRatio F ((y,gapLocalNormal g y),fun i => E i y)
  have he' := he.self_of_nhdsWithin hu.1
  have ht' := ht.self_of_nhdsWithin hu.1
  have hh' := hh.self_of_nhdsWithin hu.1
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  obtain ⟨hp,hq⟩ := higher_frame_elliptic hf hell hM he' ht'
  obtain ⟨hB,h₀,h₁⟩ := flux_ratio_rates hl hs hg hu hm hr hd hdiv he ht hp hq hb hL
  have hrep : ∀ᶠ y in 𝓝[S] x, Z y = Real.log (u y) + B y := by
    filter_upwards [hZ,hh,hE,self_mem_nhdsWithin,
      (gap_local_normal_eventually hg).filter_mono nhdsWithin_le_nhds] with y hz hy hE' hys hg'
    rw [hz,flux_intrinsic_ratio_eq hs hys hg'.2.2.1 hy,← hE']
  obtain ⟨hdZ,hR,hre,hrv⟩ :=
    flux_log_gradient_rates hs hu.1 hg hdiff hpos hgrad (he'.1 0) (ht' 0) hB hrep
  have ha : a = fluxOrientedFrame n e := hE.self_of_nhdsWithin hu.1
  have hd₁ : l ≤ P 1 1 := by simpa [frameQuadratic] using! (hq 0 1).1
  have hd₂ : 0 < frameHessian (F x) n (fluxOrientedFrame n e) 1 1 := by
    rw [← ha]
    exact hl.trans_le hd₁
  have hM₀ : 0 ≤ M := (norm_nonneg (joP F (γ t,gapLocalNormal g (γ t)))).trans hM
  have hmix : |P 0 1 / P 1 1| ≤ M / l := by
    rw [abs_div,abs_of_pos (hl.trans_le hd₁)]
    have hj : |P 0 1| ≤ M := by
      have hh₀ : ‖joP F (x,n) (a 0)‖ ≤ M := by
        simpa only [show ‖a 0‖ = 1 from he'.1 0,mul_one] using
          (joP F (x,n)).le_of_opNorm_le hM (a 0)
      simpa only [show ‖a 1‖ = 1 from he'.1 1,mul_one,Real.norm_eq_abs] using!
        (joP F (x,n) (a 0)).le_of_opNorm_le hh₀ (a 1)
    exact div_le_div₀ hM₀ hj hl hd₁
  refine ⟨hdZ,?_⟩
  rw [flux_intrinsic_tensor_eq hs hu.1 hg hh',flux_radial_a_eq hs hu.1 hg hh']
  have hv : a 1 = tubeCross n e := congrFun ha 1
  have hw : |⟪R,tubeCross n e⟫ + m * (P 0 1 / P 1 1)| ≤ L * (1 + gapBaseCurvature S x) := by
    rw [hrv,← hv]
    exact h₁
  have hQ : frameHessian (F (γ t)) n (fluxOrientedFrame n e) = P := by rw [← ha]
  have h₀' : |⟪R,e⟫ - 1/u x| ≤ L * (1 + gapBaseCurvature S x) := by rw [hre]; exact h₀
  have h := flux_tensor_error (m := m) hn (he'.1 0) (ht' 0) hf hh' hd₂ hR hM h₀'
  change |⟪R,tubeCross n e⟫ + m * (_ / _)| ≤ _ → _ at h
  simp only [show E 0 (γ t) = e from rfl,hQ] at h
  have hw' : ‖fluxTensor F x n R - ((P.det / P 1 1) / u x) • e‖ ≤
      M * (2*(L * (1 + gapBaseCurvature S x)) + |m - 1/u x| * |P 0 1 / P 1 1|) := h hw
  change ‖fluxTensor F (γ t) n R - (((frameHessian (F (γ t)) n (fluxOrientedFrame n e)).det /
    (frameHessian (F (γ t)) n (fluxOrientedFrame n e)) 1 1) / u x) • e‖ ≤ _
  rw [hQ]
  exact hw'.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hmix (abs_nonneg _)) _) hM₀)
end RemovableSingularityLean.IntrinsicFlux
