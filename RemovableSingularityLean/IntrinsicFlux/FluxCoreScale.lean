/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature control of the scale in the core trace estimate

§5. Use the fourfold bound for the same selected center.
All rays of the fan remain in its fourfold ball up to twice the
offset by unit speed, independently of any minimizing property.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

variable {S : Set E3} {p : E3} {d k : ℝ}

theorem flux_core_scale_of_distance {x : E3}
    (hs : embedded_surface S) (hp : p ∈ S) (hd : 0 < d) (hk : 0 < k)
    (hfour : ∀ y ∈ S, D S p y ≤ E (4 * (k * R S d p)) →
      d / 2 ≤ R S d p * (1 + gapBaseCurvature S y))
    (hx : x ∈ S) (h : D S p x ≤ E (2 * (k * R S d p / 20))) :
    let l := k * R S d p / 20
    1 / l ≤ 40 / (k * d) * (1 + gapBaseCurvature S x) ∧
      ∀ f : ℝ, 2 * f ^ 2 / l ^ 2 ≤
        4 * (40 / (k * d)) ^ 2 * (1 + gapBaseCurvature S x ^ 2) * f ^ 2 := by
  intro l
  have hr := mul_pos hk (cappedRadius_pos hs hd hp)
  have hl : 0 < l := div_pos hr (by norm_num)
  have hcurv := hfour x hx (h.trans (ENNReal.ofReal_le_ofReal (by linarith only [hr])))
  have hi : 1 / l ≤ 40 / (k * d) * (1 + gapBaseCurvature S x) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hl (mul_pos hk hd), one_mul]
    unfold l
    linarith only [mul_le_mul_of_nonneg_left hcurv hk.le]
  refine ⟨hi, ?_⟩
  intro f
  have hb : (1 + gapBaseCurvature S x) ^ 2 ≤ 2 * (1 + gapBaseCurvature S x ^ 2) := by
    linarith only [sq_nonneg (1 - gapBaseCurvature S x)]
  calc
    _ = 2 * f ^ 2 * (1 / l) ^ 2 := by rw [div_pow (1 : ℝ), one_pow, mul_one_div]
    _ ≤ 2 * f ^ 2 * (40 / (k * d) * (1 + gapBaseCurvature S x)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2) (by positivity)
    _ = 2 * f ^ 2 * (40 / (k * d)) ^ 2 * (1 + gapBaseCurvature S x) ^ 2 := by
      rw [mul_pow, ← mul_assoc]
    _ ≤ 2 * f ^ 2 * (40 / (k * d)) ^ 2 * (2 * (1 + gapBaseCurvature S x ^ 2)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem flux_core_scale {P : Set E3} {δ : ℝ} {A : ℝ × ℝ → E3 × E3}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k) (hk' : k ≤ 1 / 128)
    (hfour : ∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (4 * (k * R S d p)) →
      d / 2 ≤ R S d p * (1 + gapBaseCurvature S x) ∧
        R S d p * (1 + gapBaseCurvature S x) ≤ 2)
    (hp : p ∈ P) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2 * d)))
    (h0 : ∀ θ, (A (0, θ)).1 = p) :
    let l := k * R S d p / 20
    ∀ t ∈ Icc 0 (2 * l), ∀ θ : ℝ, let x := (A (t, θ)).1
      1 / l ≤ 40 / (k * d) * (1 + gapBaseCurvature S x) ∧
        ∀ f : ℝ, 2 * f ^ 2 / l ^ 2 ≤
          4 * (40 / (k * d)) ^ 2 * (1 + gapBaseCurvature S x ^ 2) * f ^ 2 := by
  intro l t ht θ x
  have hps : p ∈ S := (h0 θ) ▸ (hA 0 ⟨neg_lt_zero.mpr hδ, by positivity⟩ θ).1.1
  have hsmall : 2 * l < 2 * d := by
    unfold l
    linarith only [mul_le_mul_of_nonneg_left (cappedRadius_le_cap hd.le S p) hk.le,
      mul_le_mul_of_nonneg_right hk' hd.le, hd]
  have hseg : Icc 0 t ⊆ Ioo (-δ) (2 * d) := fun _ h =>
    ⟨(neg_lt_zero.mpr hδ).trans_le h.1, h.2.trans_lt (ht.2.trans_lt hsmall)⟩
  have hx : x ∈ S := (hA t (hseg (right_mem_Icc.mpr ht.1)) θ).1.1
  have h := mass_unit_distance (γ := fun s => (A (s, θ)).1) (V := fun s => (A (s, θ)).2)
    ht.1 (fun s hu => (hA s (hseg hu) θ).1)
  rw [h0] at h
  exact flux_core_scale_of_distance hs hps hd hk (fun y hy hy' => (hfour p hp y hy hy').1)
    hx (h.trans (ENNReal.ofReal_le_ofReal ht.2))

end RemovableSingularityLean.IntrinsicFlux
