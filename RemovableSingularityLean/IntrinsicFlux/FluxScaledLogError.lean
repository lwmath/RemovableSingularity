/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCellLogError
public import RemovableSingularityLean.IntrinsicFlux.FluxRatioBounds
import RemovableSingularityLean.IntrinsicFlux.FluxScalePatch
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform pointwise estimate for the corrected radial field

§5. Choose a single bound before translating
and rescaling the integrand, the choice of branch and its normal.
Only the coefficient of the logarithmic radius is differentiated.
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

local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

theorem flux_scaled_log_error {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : E3) (τ : ℝ), ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    let G := fun y : E3 => F (c + τ • y)
    ∀ {S : Set E3} {g : E3 → ℝ} {γ V : ℝ → E3} {t m : ℝ} {E : Fin 2 → E3 → E3},
      embedded_surface S → γ t ∈ K → defines_surface_at 2 g S (γ t) →
      MassUnitAt S γ V t → (∀ᶠ r in 𝓝 t, γ r ∈ S) →
      (∀ᶠ r in 𝓝 t, E 0 (γ r) = V r) → (∀ i, DifferentiableAt ℝ (E i) (γ t)) →
      fluxHasDiv S (E 0) (γ t) m →
      (∀ᶠ y in 𝓝[S] (γ t), Orthonormal ℝ (fun i => E i y)) →
      (∀ᶠ y in 𝓝[S] (γ t), ∀ i, ⟪gapLocalNormal g y,E i y⟫ = 0) →
      (∀ᶠ y in 𝓝[S] (γ t), (fun i => E i y) = fluxOrientedFrame (gapLocalNormal g y) (E 0 y)) →
      ∀ {u Z : E3 → ℝ}, DifferentiableAt ℝ u (γ t) → 0 < u (γ t) →
      gapBaseGradient S u (γ t) = E 0 (γ t) →
      (∀ᶠ y in 𝓝[S] (γ t), Z y = Real.log (u y) + fluxIntrinsicRatio G S y (E 0 y)) →
      let x := γ t
      let e := E 0 x
      let R := gapBaseGradient S Z x
      DifferentiableWithinAt ℝ Z S x ∧
        ‖fluxIntrinsicTensor G S x R - (fluxRadialA G S x e / u x) • e‖ ≤
          C * (1 + gapBaseCurvature S x + |m - 1/u x|) := by
  obtain ⟨L,hL,hbnd⟩ := flux_ratio_bounds hl hf hell
  obtain ⟨M,hM,hsize,_⟩ := white_coefficient_bounds hf
  have hM' := zero_lt_one.trans_le hM
  refine ⟨M * (2*L + M/l),by positivity,?_⟩
  intro c τ hτ G S g γ V t m E hs hx hg hu hm hr hd hdiv he ht hE u Z hdiff hpos hgrad hZ x e R
  let n := gapLocalNormal g x
  have hn : ‖n‖ = 1 := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hxU : x ∈ U := closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hx
  obtain ⟨_,hh',hf',hell'⟩ := flux_scale_inputs hb hh hf hell hτ
  have hhom : ∀ᶠ y in 𝓝[S] x, ∀ z (r : ℝ), G y (r • z) = |r| * G y z :=
    ((isOpen_ball.eventually_mem hxU).filter_mono nhdsWithin_le_nhds).mono hh'
  have hj : ‖joP G (x,n)‖ ≤ M :=
    (hsize (c + τ • x,n) ⟨(flux_scale_patch hτ).2.1 hx,
      mem_closedBall_zero_iff.mpr (hn.le.trans (by norm_num)),hn.ge⟩).1
  obtain ⟨hB,_,hD⟩ := hbnd c τ hτ _ (flux_frames_mem hx hn
    (he.self_of_nhdsWithin hu.1) (ht.self_of_nhdsWithin hu.1))
  have h := flux_cell_log_error hl hs hg hu hm hr hd hdiv he ht hE hdiff hpos hgrad hZ hhom
    (hf' x hxU n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))) (hell' x hxU n hn) hj
    (hB.differentiableAt one_ne_zero) hD
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ hM'.le
  change 2 * (L * (1 + gapBaseCurvature S x)) + |m - 1/u x| * (M/l) ≤ _
  have hk := gapBaseCurvature_nonneg S x
  have hm₀ := abs_nonneg (m - 1/u x)
  rw [← mul_assoc,mul_add (2*L + M/l)]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity)) ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hm₀
end RemovableSingularityLean.IntrinsicFlux
