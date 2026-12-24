/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialStability
public import RemovableSingularityLean.StableRemoval.RadialUpper
public import RemovableSingularityLean.StableRemoval.RadialPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small energy of the last test

§7. Apply the contraction to the same vector field as
in the logarithmic derivative. The remaining curvature term is
absorbed by stability for sufficiently small theta.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ


private theorem radial_energy_scalar {L β B C θ x y d g k : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hB : 0 < B) (hC : 0 < C)
    (hg : 0 ≤ g) (hk : 0 ≤ k) (hy : 0 ≤ y)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hd : d ≤ θ)
    (hy' : y ≤ (θ*x + d)/β) (hx' : x^2 ≤ B * (1+k))
    (hg' : L*g ≤ y^2 + L*θ^4) (hk' : k ≤ C*(g+θ^2)) :
    let M := 1 + (2*(B+1)/β^2)/L
    let A := (1+C)*M+C
    2*A*θ^2 ≤ 1 → g+k ≤ 2*A*θ^2 := by
  intro M A hsmall
  have hM : 0 < M := by unfold M; positivity
  have h₁ : y*β ≤ θ*(x+1) := by linarith only [(le_div_iff₀ hβ).mp hy',hd]
  have h₂ : (x+1)^2 ≤ 2*(B+1)*(1+k) := by linarith only [hx',hk,sq_nonneg (x-1)]
  have hy₂ : y^2 ≤ 2*(B+1)/β^2 * (θ^2*(1+k)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (mul_nonneg hy hβ.le) h₁ 2,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg θ)]
  have ht₂ : θ^4 ≤ θ^2*(1+k) := by
    have h := pow_le_one₀ ht.le ht' (n := 2)
    linarith only [mul_le_mul_of_nonneg_left
      (h.trans (le_add_of_nonneg_right hk)) (sq_nonneg θ)]
  have hg₂ : g ≤ M*(θ^2*(1+k)) := by
    apply le_of_mul_le_mul_left _ hL
    rw [← mul_assoc,show L*M = L+2*(B+1)/β^2 by
      unfold M
      rw [mul_add,mul_one,mul_comm L (_ / L),div_mul_cancel₀ _ hL.ne']]
    linarith only [hg',hy₂,mul_le_mul_of_nonneg_left ht₂ hL.le]
  have hE : g+k ≤ A*θ^2*(1+g+k) := by
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hg₂ (show 0 ≤ 1+C by positivity),hk',
      show 0 ≤ (1+C)*M*θ^2*g by positivity,show 0 ≤ C*θ^2*(g+k) by positivity]
  linarith only [hE,mul_le_mul_of_nonneg_right hsmall (add_nonneg hg hk)]

theorem radial_energy {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L) (hL' : L ≤ 1)
    (hh : ∀ y z : E3, ∀ t : ℝ, F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary F S P₀) (hst : stable F S P₀)
    (hc : ContinuousOn N S) (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {α : ℝ} (hα : α < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f : E3 → ℝ} {Γ : E3 → E3} {θ d : ℝ},
      0 < θ → θ < 1/8 → A*θ^2 ≤ 1 → d ≤ θ →
      (∃ J, LipschitzOnWith J f S) → HasCompactSupport (S.domRestrict f) →
      (∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ θ) → (∫ x in S, f x^2 ∂μ) = 1 →
      (∀ x ∈ S, ⟪N x,Γ x⟫ = 0) → IntegrableOn (radialDefect S f Γ) S μ →
      (∫ x in S, radialDefect S f Γ x ∂μ) ≤ θ^4 →
      let Y := radialWeighted F N (fun y => fluxOrientedFrame (N y) (e y)) f
      ∀ (hY : MemLp (Y Γ) 2 ((μ).restrict S))
        (hZ : MemLp (Y (radialX F S N e)) 2 ((μ).restrict S)),
        ‖hY.toLp _ - θ • hZ.toLp _‖ ≤ α * ‖hY.toLp _‖ + d →
          (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
            f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ A * θ^2 := by
  obtain ⟨B,hB,hX⟩ := radial_X_upper hL hL' hf hell hs hp hc hn he hγ
  obtain ⟨C,hC,hstab⟩ := radial_stability hL hh hf hell hs hp hstat hst hc hn
  have hβ : 0 < 1-α := sub_pos.mpr hα
  let M := 1 + (2*(B+1)/(1-α)^2)/L
  let A := (1+C)*M+C
  have hA : 0 < 2*A := by unfold A M; positivity
  refine ⟨2*A,hA,?_⟩
  intro f Γ θ d ht ht' hsmall hd hl hk hr hm hΓ hiδ hδ Y hY hZ hcon
  have hiM : IntegrableOn (fun x => f x^2) S μ := by
    by_contra h
    exact one_ne_zero (hm.symm.trans (integral_undef h))
  obtain ⟨hiG,hiH,hk'⟩ := hstab hl hk ht'.le hr hm
  have hx' := hX (fun x hx hz => (hr x hx hz).trans_lt ht') hiM hm hiH hZ
  have hy' := radial_field_bound hα ht.le hcon
  have hg' := (radial_gradient_bound hL hf hell hs hp hn he hΓ hiG hiδ hY).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ hL.le))
  rw [integral_add hiG hiH]
  exact radial_energy_scalar hL hβ hB hC (integral_nonneg (fun _ => by positivity))
    (integral_nonneg (fun _ => by positivity)) (norm_nonneg _) ht (by linarith only [ht'])
    hd hy' hx' hg' hk' hsmall

end RemovableSingularityLean.StableRemoval
