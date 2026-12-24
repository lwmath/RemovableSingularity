/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherPrincipal
public import RemovableSingularityLean.OneSidedCurvature.HigherAngularLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pointwise bounds used in the signed logarithmic test

§4. The constants for ellipticity, flux growth and the
lower divergence bound precede the point and the tangent frame.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open RemovalCriteria Matrix
open scoped RealInnerProductSpace

local notation "Vec" => Fin 2 → ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

local notation "J" => (!![0, -1; 1, 0] : Mat)

private theorem higher_perturbation {c b D V : ℝ} {Y Z W : E3}
    (hc : 0 < c) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (h₁ : c * ‖Z‖^2 ≤ ⟪W,Z⟫) (h₂ : ‖W‖ ≤ b * ‖Z‖) (h₃ : ‖W - Y‖^2 ≤ D * V^2) :
    c / 2 * ‖Z‖^2 - D / (2*c) * V^2 ≤ ⟪Y,Z⟫ ∧
      ‖Y‖ ≤ max b (Real.sqrt D) * (‖Z‖ + V) := by
  constructor
  · have hh := (le_abs_self _).trans (abs_real_inner_le_norm (W - Y) Z)
    rw [inner_sub_left] at hh
    apply le_of_mul_le_mul_left _ (show 0 < 2 * c by positivity)
    rw [mul_sub, ← mul_assoc, ← mul_assoc (2*c) (D / (2*c)), mul_div_cancel₀ _ (by positivity)]
    linarith only [sq_nonneg (c * ‖Z‖ - ‖W-Y‖), h₃, mul_le_mul_of_nonneg_left h₁ hc.le,
      mul_le_mul_of_nonneg_left hh hc.le]
  · have h : ‖W-Y‖ ≤ Real.sqrt D * V := by
      apply le_of_sq_le_sq _ (by positivity)
      rwa [mul_pow,Real.sq_sqrt hD]
    have hi := norm_sub_le W (W - Y)
    rw [sub_sub_cancel] at hi
    rw [mul_add]
    exact hi.trans (add_le_add
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hV)))

private theorem higher_det_size {L V : ℝ} {A : Mat} (ha : ∀ i j, |A i j| ≤ L * V) :
    |-A.det| ≤ (2 * L^2) * V^2 := by
  have hh (i j k t) : |A i j * A k t| ≤ (L * V)^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (ha i j) (ha k t) (abs_nonneg _) ((abs_nonneg _).trans (ha i j))
  rw [abs_neg, Matrix.det_fin_two]
  exact (abs_sub _ _).trans ((add_le_add (hh 0 0 1 1) (hh 0 1 1 0)).trans_eq (by ring))

theorem higher_flux_bounds {l L C : ℝ} (hl : 0 < l) (hL : 0 < L) (hC : 0 < C) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ {P A : Mat} {e : Fin 2 → E3} {a b V : ℝ} {X Y : Vec},
        P.IsSymm → frameElliptic l L P → Orthonormal ℝ e → 1 ≤ V →
        V ^ 2 = 1 + a ^ 2 + b ^ 2 → (∀ i j, |A i j| ≤ L * V) →
        higherSq (higherDefect P X Y) ≤ C * V ^ 4 →
        let G := higherAmbient e (higherLog a b V X Y)
        let W := higherAmbient e (J *ᵥ higherAngular a b V X Y)
        c * ‖G‖ ^ 2 - D * V ^ 2 ≤ ⟪W,G⟫ ∧ ‖W‖ ≤ D * (‖G‖ + V) ∧
          -D * V ^ 2 ≤ -higherAngularDensity a b V X Y (-A.det) := by
  let d := L * C / l^2
  let k := l / L
  let D := max (d / (2*k)) (max (max (2*L/l) (Real.sqrt d)) (C / (2*l) + 2*(2*L^2)))
  have hd : 0 < d := by unfold d; positivity
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k / 2,D,by positivity,lt_of_lt_of_le (show 0 < d / (2*k) by positivity) (le_max_left _ _),?_⟩
  intro P A e a b V X Y hs hp he hv heq ha hr G W
  have hV := zero_le_one.trans hv
  obtain ⟨h₁,h₂⟩ := higher_principal_bounds hl hL hs hp he (higherLog a b V X Y)
  have he' := higher_flux_error hl hL.le hs hp X Y hC.le heq hr
  rw [← higher_ambient_sq he, higher_ambient_sub] at he'
  obtain ⟨hi,hj⟩ := higher_perturbation hk hV hd.le h₁ h₂ he'
  have hg := higher_div_lower hl hs hp X Y hC.le heq hr (higher_det_size ha)
  exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) _).trans hi,
    hj.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (add_nonneg (norm_nonneg _) hV)),
    (mul_le_mul_of_nonneg_right (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _)))
      (sq_nonneg _)).trans hg⟩

end RemovableSingularityLean.OneSidedCurvature
