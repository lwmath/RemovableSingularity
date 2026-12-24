/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWedgeEstimate
public import RemovableSingularityLean.IntrinsicFlux.FluxWeakWedge

/-!
# Pullback of the weak exterior derivative to a polar chart

§5. The chart sends the first coordinate vector to the
radial field and the second to the scaled transverse field. Applying
the chain rule gives a single transverse factor in each alternating term.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open MeasureTheory Metric

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_wedge_pull {r R : ℝ} {X : Plane → E3} {N : E3 → E3}
    {E : Fin 2 → E3 → E3} {J : Plane → ℝ} {B : Data → Cov} {ψ : Plane → ℝ}
    (hr : 0 < r) (hrR : r < R)
    (h : ∀ y ∈ ball (0 : Plane) R, ContDiffAt ℝ 1 X y ∧
      ContDiffAt ℝ 1 (fluxMovingCovector B N E) (X y) ∧ ContDiffAt ℝ 1 N (X y) ∧
      D X y (b 0) = E 0 (X y) ∧ D X y (b 1) = J y • E 1 (X y))
    (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) (ht : tsupport ψ ⊆ ball (0 : Plane) r) :
    let H := fluxMovingCovector B N E
    (∫ y in ball (0 : Plane) r, ψ y * (J y * fluxWedge B N E (X y))) =
      -(∫ y in ball (0 : Plane) r, D ψ y (b 0) * J y * H (X y) (D N (X y) (E 1 (X y))) -
        D ψ y (b 1) * H (X y) (D N (X y) (E 0 (X y)))) := by
  intro H
  have hH (y) (hy : y ∈ ball (0 : Plane) R) : ContDiffAt ℝ 1 (H ∘ X) y :=
    (h y hy).2.1.comp y (h y hy).1
  have hN (y) (hy : y ∈ ball (0 : Plane) R) : ContDiffAt ℝ 1 (N ∘ X) y :=
    (h y hy).2.2.1.comp y (h y hy).1
  refine Eq.trans ?_ ((flux_weak_wedge hr hrR hH hN hψ hs ht).trans ?_)
  · refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    obtain ⟨hx,hh,hn,h₀,h₁⟩ := h y (ball_subset_ball hrR.le hy)
    have hd := hx.differentiableAt one_ne_zero
    unfold H
    simp only [fluxWedge, fderiv_comp y (hh.differentiableAt one_ne_zero) hd,
      fderiv_comp y (hn.differentiableAt one_ne_zero) hd, ContinuousLinearMap.comp_apply,
      h₀, h₁, map_smul, smul_apply, smul_eq_mul, mul_sub]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  obtain ⟨hx,_,hn,h₀,h₁⟩ := h y (ball_subset_ball hrR.le hy)
  simp only [fderiv_comp y (hn.differentiableAt one_ne_zero) (hx.differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, Function.comp_apply, h₀, h₁, map_smul, smul_eq_mul, mul_assoc]

end RemovableSingularityLean.IntrinsicFlux
