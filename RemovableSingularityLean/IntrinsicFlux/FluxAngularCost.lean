/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVArea
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the coefficient of the terminal trace

Bound all terms multiplied by the small parameter by a common
multiple of the energy plus the trace. Choose that parameter before
bounding the remaining energy coefficients. The argument applies
also when one of the three integrals is infinite.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open LocalGeometry
open scoped ENNReal Real
local notation "E" => ENNReal.ofReal

private theorem flux_cost_trace (a b c d e h i k W J : ℝ≥0∞) :
    let R := a*W + b*J
    let L := c*(d*J + W) + e*W + h*R
    let R₁ := i*(2*W + k*(L + e*W))
    let M := a+b
    let N := c*(d+1) + e + h*M
    R + R₁ + L ≤ (M + i*(2 + k*(N + e)) + N)*(W+J) := by
  intro R L R₁ M N
  have hw : W ≤ W+J := le_self_add
  have hj : J ≤ W+J := le_add_self
  have hR : R ≤ M*(W+J) := by
    unfold M
    rw [add_mul]
    exact add_le_add (mul_le_mul_right hw _) (mul_le_mul_right hj _)
  have hL : L ≤ N*(W+J) := by
    unfold N
    rw [add_mul,add_mul,mul_assoc c,add_mul d,one_mul,mul_assoc h]
    exact add_le_add (add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_right hj _) hw) _)
      (mul_le_mul_right hw _)) (mul_le_mul_right hR _)
  have hR₁ : R₁ ≤ i*(2 + k*(N + e))*(W+J) := by
    rw [mul_assoc i,add_mul,mul_assoc k,add_mul]
    exact mul_le_mul_right (add_le_add (mul_le_mul_right hw _)
      (mul_le_mul_right (add_le_add hL (mul_le_mul_right hw _)) _)) _
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add hR hR₁) hL

private theorem flux_cost_energy (a b c d W W₁ : ℝ≥0∞) :
    a*(c*W) + b*(d*W₁) + c*W ≤ (a*c + b*d + c)*(W + W₁) := by
  rw [add_mul,add_mul,mul_assoc a c,mul_assoc b d]
  exact add_le_add (add_le_add (mul_le_mul_right (mul_le_mul_right le_self_add _) _)
    (mul_le_mul_right (mul_le_mul_right le_add_self _) _)) (mul_le_mul_right le_self_add _)

private theorem flux_cost_choose {ε : ℝ} (hε : 0 < ε) (m : ℝ)
    {C D H : ℝ≥0∞} (hC : C < ⊤) (hD : D < ⊤) (hH : H < ⊤) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℝ≥0∞, N < ⊤ ∧ ∀ W W₁ J I Q : ℝ≥0∞,
      I ≤ D*(W+J) → Q ≤ H*(W+W₁) →
      C*W + (E η * I + E ((24*m)^2 / (4*η)) * Q) ≤ N*(W+W₁) + E ε * J := by
  let η := ε/(D.toReal+1)
  have hη : 0 < η := by unfold η; positivity
  have hsmall : E η * D ≤ E ε := by
    rw [← ENNReal.ofReal_toReal hD.ne,← ENNReal.ofReal_mul hη.le]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold η
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hε]
  let K := E ((24*m)^2 / (4*η))
  have hK : K < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨η,hη,C + E η*D + K*H,by finiteness,?_⟩
  intro W W₁ J I Q hI hQ
  let Y := W+W₁
  have hw : W ≤ Y := le_self_add
  have hI' : I ≤ D*(Y+J) := hI.trans (mul_le_mul_right (add_le_add hw le_rfl) _)
  calc
    _ ≤ C*Y + (E η * (D*(Y+J)) + K*(H*Y)) := add_le_add (mul_le_mul_right hw _)
      (add_le_add (mul_le_mul_right hI' _) (mul_le_mul_right hQ _))
    _ = (C + E η*D + K*H)*Y + E η*D*J := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left hsmall _)

theorem flux_angular_cost {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (b₁ C H d k m L₀' : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℝ≥0∞, N < ⊤ ∧ ∀ W W₁ J₀ : ℝ≥0∞,
    let c₀ := E (2*π)
    let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
    let C₀ := 2 * (c₀^2 + 1) * (2 * (D₀ + 1) + (E 14)^2 * c₀^2)
    let R := (2*C₀ + 4*c₀^2)*W + (4*E svAreaFactor*c₀)*J₀
    let L₀ := E 16 * (E svAreaFactor * J₀ + W) + E (2 * (40/(k*d))^2) * W + (E δ)⁻¹^2 * R
    let R₁ := E C * (2*W + E (2 * (80/b₁)^2) * (L₀ + E (2 * (40/(k*d))^2) * W))
    let C₁ := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
    let C₂ := 2 * (c₀^2 + 1) * (1 + (E 8)^2 * c₀^2)
    let H₀ := (2*(E 32)^2)*(C₁ * W) + (2*(E 576)^2+1)*(C₂ * W₁)
    let C₃ := E m + E L₀' + 9 * E m * c₀^2 + E L₀' * C₁
    C₃ * W + (E η * (R + R₁ + L₀) + E ((24*m)^2 / (4*η)) * (H₀ + C₁ * W)) ≤
      N * (W + W₁) + E ε * J₀ := by
  let c₀ := E (2*π)
  let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
  let C₀ := 2 * (c₀^2 + 1) * (2 * (D₀ + 1) + (E 14)^2 * c₀^2)
  let C₁ := 2 * (c₀^2 + 1) * (2 + (E 8)^2 * c₀^2)
  let C₂ := 2 * (c₀^2 + 1) * (1 + (E 8)^2 * c₀^2)
  let C₃ := E m + E L₀' + 9 * E m * c₀^2 + E L₀' * C₁
  let e := E (2 * (40/(k*d))^2)
  let M := 2*C₀ + 4*c₀^2 + 4*E svAreaFactor*c₀
  let P := E 16 * (E svAreaFactor + 1) + e + (E δ)⁻¹^2 * M
  let D := M + E C * (2 + E (2 * (80/b₁)^2) * (P + e)) + P
  let F := (2*(E 32)^2)*C₁ + (2*(E 576)^2+1)*C₂ + C₁
  have hc : c₀ < ⊤ := ENNReal.ofReal_lt_top
  have hD₀ : D₀ < ⊤ := ENNReal.ofReal_lt_top
  have hC₀ : C₀ < ⊤ := by unfold C₀; finiteness
  have hC₁ : C₁ < ⊤ := by unfold C₁; finiteness
  have hC₂ : C₂ < ⊤ := by unfold C₂; finiteness
  have hC₃ : C₃ < ⊤ := by unfold C₃; finiteness
  have he : e < ⊤ := ENNReal.ofReal_lt_top
  have hM : M < ⊤ := by unfold M; finiteness
  have hi : (E δ)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hδ)
  have hP : P < ⊤ := by unfold P; finiteness
  have hD : D < ⊤ := by unfold D; finiteness
  have hF : F < ⊤ := by unfold F; finiteness
  obtain ⟨η,hη,N,hN,hcost⟩ := flux_cost_choose hε m hC₃ hD hF
  refine ⟨η,hη,N,hN,?_⟩
  intro W W₁ J₀ _ _ _ R L₀ R₁ _ _ H₀ _
  exact hcost W W₁ J₀ (R + R₁ + L₀) (H₀ + C₁*W)
    (flux_cost_trace (2*C₀ + 4*c₀^2) (4*E svAreaFactor*c₀) (E 16) (E svAreaFactor)
      e ((E δ)⁻¹^2) (E C) (E (2 * (80/b₁)^2)) W J₀)
    (flux_cost_energy (2*(E 32)^2) (2*(E 576)^2+1) C₁ C₂ W W₁)

end RemovableSingularityLean.IntrinsicFlux
