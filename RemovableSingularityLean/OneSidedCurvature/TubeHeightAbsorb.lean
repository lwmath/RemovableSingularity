/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogWeak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Absorbing the two logarithmic derivatives

§4. The small parameter depends on p, ellipticity and
height coercivity. The density bound and the quadratic tilt error
do not involve the shift.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

private theorem tube_height_penalty {l p c : ℝ} (hl : 0 < l) (hp : 0 < p) (hc : 0 < c) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {η f H : ℝ} {a G : E3}, η ∈ Ioo (0 : ℝ) 1 →
      0 ≤ f → 0 < H → ‖G‖ ≤ 2 * f →
      let b := η • a - ((p + η) / H) • G
      ξ * η ^ 2 * ‖a‖ ^ 2 ≤ l / 4 * ‖b‖ ^ 2 + p * c / 4 * (f / H) ^ 2 := by
  let ξ := min (l / 8) (p * c / (32 * (p + 1) ^ 2))
  refine ⟨ξ,by unfold ξ; positivity,?_⟩
  intro η f H a G hη hf hH hG b
  have he := hη.1
  have hξ : 0 < ξ := by unfold ξ; positivity
  have ht : η * ‖a‖ ≤ ‖b‖ + 2 * (p + 1) * (f / H) := by
    have hv := norm_add_le b (((p + η) / H) • G)
    rw [show b + ((p + η) / H) • G = η • a from sub_add_cancel _ _,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he,
      abs_of_pos (by positivity : 0 < (p + η) / H)] at hv
    refine hv.trans (add_le_add_right ?_ _)
    calc
      _ ≤ (p + 1) / H * (2 * f) := mul_le_mul
        (div_le_div_of_nonneg_right (by linarith [hη.2]) hH.le) hG (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  have ha : η ^ 2 * ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 8 * (p + 1) ^ 2 * (f / H) ^ 2 := by
    linarith only [hs,sq_nonneg (‖b‖ - 2 * (p + 1) * (f / H))]
  have h₁ : ξ ≤ l / 8 := min_le_left _ _
  have h₂ : ξ * (32 * (p + 1) ^ 2) ≤ p * c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left ha hξ.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖b‖),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (f / H))]

private theorem tube_height_density {p c R : ℝ} (hp : 0 < p) (hc : 0 < c) (hR : 0 < R)
    {η f H d v : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hf : 0 ≤ f) (hH : 0 < H)
    (hd : d ≤ R * (f + H)) (hv : c * f ^ 2 ≤ v) :
    let T := (p + 1) * R
    p * c / 2 * (f / H) ^ 2 - (T + T ^ 2 / (2 * (p * c))) ≤
      (p + η) * (v / H ^ 2 - d / H) := by
  intro T
  have he := hη.1
  have h₁ : (p + η) * (d / H) ≤ T * (f / H + 1) := by
    calc
      _ ≤ (p + η) * (R * (f + H) / H) := by gcongr
      _ ≤ (p + 1) * (R * (f + H) / H) := by gcongr; exact hη.2.le
      _ = _ := by unfold T; field_simp
  have h₂ : p * c * (f / H) ^ 2 ≤ (p + η) * (v / H ^ 2) := by
    rw [div_pow,← mul_div_assoc, mul_assoc p c, mul_div_assoc]
    exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hv (sq_nonneg _))
      (by positivity) (by positivity)
  have hy : T * (f / H) ≤ p * c / 2 * (f / H) ^ 2 + T ^ 2 / (2 * (p * c)) := by
    generalize f / H = z
    field_simp
    linarith only [sq_nonneg (p * c * z - T)]
  linarith only [h₁,h₂,hy]


theorem tube_height_absorb {l p c R A K : ℝ} (hl : 0 < l) (hp : 0 < p) (hc : 0 < c)
    (hR : 0 < R) (hA : 0 < A) (hK : 0 < K) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ {C : ℝ}, 0 < C → ∃ E : ℝ, 0 < E ∧
      ∀ {η f H D₀ d ψ J : ℝ} {a G Y V : E3} {P : E3 →L[ℝ] E3 →L[ℝ] ℝ},
      η ∈ Ioo (0 : ℝ) 1 → 0 ≤ f → 0 < H → 0 ≤ ψ → ‖G‖ ≤ 2 * f →
      d ≤ R * (f + H) → c * f ^ 2 ≤ ⟪Y,G⟫ →
      ‖Y - (toDual ℝ E3).symm (P G)‖ ≤ A * f ^ 2 →
      η * P a V - K * η * ‖V‖ - ψ * (ξ * η ^ 2 * ‖a‖ ^ 2 + C * (1 + D₀ ^ 2)) ≤ J →
      let b := η • a - ((p + η) / H) • G
      P b V - E * (1 + f ^ 2 / H) * ‖V‖ +
        ψ * (p * c / 4 * (f / H) ^ 2 - l / 4 * ‖b‖ ^ 2 - E * (1 + D₀ ^ 2)) ≤
        J - (p + η) * (ψ / H * d + ⟪Y,H⁻¹ • V - (ψ / H ^ 2) • G⟫) := by
  obtain ⟨ξ,hξ,hpen⟩ := tube_height_penalty hl hp hc
  refine ⟨ξ,hξ,?_⟩
  intro C hC
  let T := (p + 1) * R
  let B₀ := T + T ^ 2 / (2 * (p * c))
  let E := K + (p + 1) * A + C + B₀
  have hB : 0 < B₀ := by unfold B₀ T; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨E,hE,?_⟩
  intro η f H D₀ d ψ J a G Y V P hη hfn hH hψ hG hd hco hq hJ b
  have he := hη.1
  have hd' := tube_height_density hp hc hR hη hfn hH hd hco
  have hp' := hpen (a := a) hη hfn hH hG
  have h₀ : C * (1 + D₀ ^ 2) + B₀ ≤ E * (1 + D₀ ^ 2) := by
    have hu : C + B₀ ≤ E := by unfold E; linarith only [hK,hA,mul_pos hp hA]
    linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1 + D₀ ^ 2),
      show 0 ≤ B₀ * D₀ ^ 2 by positivity]
  have h₁ : p * c / 4 * (f / H) ^ 2 - l / 4 * ‖b‖ ^ 2 - E * (1 + D₀ ^ 2) ≤
      (p + η) * (⟪Y,G⟫ / H ^ 2 - d / H) - (ξ * η ^ 2 * ‖a‖ ^ 2 + C * (1 + D₀ ^ 2)) := by
    dsimp only at hp' hd'
    change p * c / 2 * (f / H) ^ 2 - B₀ ≤ _ at hd'
    unfold b
    linarith only [hd',hp',h₀]
  have h₂ : ⟪Y,V⟫ - P G V ≤ A * f ^ 2 * ‖V‖ := by
    have hu := (le_abs_self _).trans ((abs_real_inner_le_norm _ V).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
    rwa [inner_sub_left,toDual_symm_apply] at hu
  have h₃ : K * η + (p + η) / H * (A * f ^ 2) ≤ E * (1 + f ^ 2 / H) := by
    have hk : K * η ≤ E := by
      unfold E
      linarith only [mul_le_mul_of_nonneg_left hη.2.le hK.le,hC,hB,hA,mul_pos hp hA]
    have ha : (p + η) * A ≤ E := by
      unfold E
      linarith only [mul_le_mul_of_nonneg_right hη.2.le hA.le,hK,hC,hB]
    rw [show (p + η) / H * (A * f ^ 2) = (p + η) * A * (f ^ 2 / H) by ring,
      mul_add E,mul_one]
    exact add_le_add hk (mul_le_mul_of_nonneg_right ha (by positivity))
  have h₄ : P b V - E * (1 + f ^ 2 / H) * ‖V‖ ≤
      η * P a V - K * η * ‖V‖ - (p + η) / H * ⟪Y,V⟫ := by
    simp only [b,map_sub,map_smul,sub_apply,
      smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right h₃ (norm_nonneg V),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (p + η) / H)]
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  refine (add_le_add h₄ (mul_le_mul_of_nonneg_left h₁ hψ)).trans ?_
  calc
    _ = (η * P a V - K * η * ‖V‖ - ψ * (ξ * η ^ 2 * ‖a‖ ^ 2 + C * (1 + D₀ ^ 2))) -
        (p + η) * (ψ / H * d + (H⁻¹ * ⟪Y,V⟫ - ψ / H ^ 2 * ⟪Y,G⟫)) := by ring
    _ ≤ _ := by gcongr


end RemovableSingularityLean.OneSidedCurvature
