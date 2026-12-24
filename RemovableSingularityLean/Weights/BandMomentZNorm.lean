/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentResidualSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three terms of the projected recurrence in radial area

§7. Optimize the quadratic inequality after integration.
Only an upper integral is needed on the exceptional set. Neither the
terminal coefficient nor the choice of a frame has to be measurable.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal

private theorem band_moment_z_add {P : E3 →L[ℝ] E3 →L[ℝ] ℝ}
    (hp : ∀ x, 0 ≤ P x x) (x y : E3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P (x+y) (x+y) ≤ (a+b)*(P x x/a + P y y/b) := by
  have hh := hp (b • x - a • y)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul] at hh
  simp only [map_add,add_apply]
  field_simp
  linarith only [hh]

private theorem band_moment_z_optimize {v A B D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (h : ∀ a b d : ℝ, 0 < a → 0 < b → 0 < d →
      v ≤ (a+b+d)*(A/a+B/b+D/d)) : √v ≤ √A + √B + √D := by
  by_contra! h'
  let t := (√v - (√A + √B + √D))/4
  have ht : 0 < t := by unfold t; linarith only [h']
  have hh (x : ℝ) (hx : 0 ≤ x) : x/(√x+t) ≤ √x+t := by
    rw [div_le_iff₀ (by positivity),← sq]
    exact (sq_sqrt hx).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_right ht.le) _)
  have h₀ := h (√A+t) (√B+t) (√D+t) (by positivity) (by positivity) (by positivity)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hh A ha) (hh B hb)) (hh D hd)) (by positivity))
  rw [← sq] at h₁
  have h₂ := sqrt_le_iff.mpr ⟨by positivity,h₁⟩
  unfold t at h₂
  linarith only [h₂,h']

theorem band_moment_z_norm {U B : Set E3} {w T Y : E3 → ℝ} {K c θ e ξ : ℝ}
    {P : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Z X A : E3 → E3}
    (hu : MeasurableSet U) (hK : 0 ≤ K) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hξ : 0 ≤ ξ)
    (hw : ∀ x ∈ U, 0 ≤ w x) (hT : ∀ x ∈ U, 0 ≤ T x)
    (hY : ∀ x ∈ U, w x * P x (A x) (A x) ≤ Y x)
    (h : ∀ x ∈ U, (∀ v, 0 ≤ P x v v) ∧ ∃ D : E3,
      Z x = X x + (c*θ) • A x + c • D ∧
      w x * P x D D ≤ 2*K*(e^2*T x + B.indicator T x)) :
    let V := fun x => w x * P x (Z x) (Z x)
    let O := fun x => w x * P x (X x) (X x)
    let I := fun f : E3 → ℝ => ∫ x in U, f x ∂radialMeasure
    IntegrableOn V U radialMeasure → IntegrableOn O U radialMeasure →
    IntegrableOn Y U radialMeasure → IntegrableOn T U radialMeasure →
    (∫⁻ x in U ∩ B, E (T x) ∂radialMeasure) ≤ E ξ →
      √(I V) ≤ √(I O) + c*θ*√(I Y) + c*√(2*K*(e^2*I T + ξ)) := by
  intro V O I hv ho hy ht hrare
  have h₀ : 0 ≤ I O := setIntegral_nonneg hu fun x hx =>
    mul_nonneg (hw x hx) ((h x hx).1 _)
  have h₁ : 0 ≤ I Y := setIntegral_nonneg hu fun x hx =>
    (mul_nonneg (hw x hx) ((h x hx).1 _)).trans (hY x hx)
  have h₂ : 0 ≤ I T := setIntegral_nonneg hu hT
  have h₃ : 0 ≤ 2*K*(e^2*I T + ξ) := by positivity
  rw [show c*θ*√(I Y) = √((c*θ)^2*I Y) by rw [sqrt_mul (sq_nonneg _),sqrt_sq (mul_nonneg hc hθ)],
    show c*√(2*K*(e^2*I T + ξ)) = √(c^2*(2*K*(e^2*I T + ξ))) by rw [sqrt_mul (sq_nonneg _),sqrt_sq hc]]
  apply band_moment_z_optimize h₀ (by positivity) (by positivity)
  intro a b d ha hb hd
  let L := a+b+d
  let F := fun x => (1/a)*O x + ((c*θ)^2/b)*Y x + (c^2*2*K*e^2/d)*T x
  have hL : 0 < L := by unfold L; positivity
  have hF : IntegrableOn F U radialMeasure :=
    ((ho.const_mul _).add (hy.const_mul _)).add (ht.const_mul _)
  have hp (x) (hx : x ∈ U) :
      V x - L*F x ≤ (L*(c^2*2*K/d)) * B.indicator T x := by
    obtain ⟨hn,D,he,hD⟩ := h x hx
    let W := X x + (c*θ) • A x
    have hu' := band_moment_z_add hn (X x) ((c*θ) • A x) ha hb
    have hu'' := band_moment_z_add hn W (c • D) (add_pos ha hb) hd
    have ht' : P x (Z x) (Z x) ≤ L*(P x (X x) (X x)/a +
        (c*θ)^2*P x (A x) (A x)/b + c^2*P x D D/d) := by
      rw [he]
      refine hu''.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL.le)
      · rw [div_le_iff₀ (add_pos ha hb),mul_comm _ (a+b)]
        refine hu'.trans_eq ?_
        simp only [map_smul,smul_apply,smul_eq_mul,sq,mul_assoc]
      simp only [map_smul,smul_apply,smul_eq_mul,sq,mul_assoc,le_refl]
    have hy' := mul_le_mul_of_nonneg_left (hY x hx) (by positivity : 0 ≤ L*((c*θ)^2/b))
    have hd' := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ L*(c^2/d))
    have hv' := mul_le_mul_of_nonneg_left ht' (hw x hx)
    unfold V F O
    simp only [div_eq_mul_inv] at hy' hd' hv' ⊢
    linarith only [hy',hd',hv']
  have hbound := band_moment_rare_error (g := fun x => V x - L*F x) hu (hv.sub (hF.const_mul L))
    (by positivity : 0 ≤ L*(c^2*2*K/d)) hξ hrare
    ((ae_restrict_mem hu).mono fun x hx => hp x hx)
  have hi : IntegrableOn (fun x => (1/a)*O x + ((c*θ)^2/b)*Y x) U radialMeasure :=
    (ho.const_mul _).add (hy.const_mul _)
  rw [integral_sub hv (hF.const_mul L),integral_const_mul] at hbound
  unfold F at hbound
  rw [integral_add hi (ht.const_mul _),integral_add (ho.const_mul _) (hy.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at hbound
  change I V - L*((1/a)*I O + ((c*θ)^2/b)*I Y + (c^2*2*K*e^2/d)*I T) ≤
    L*(c^2*2*K/d)*ξ at hbound
  unfold L at hbound
  simp only [div_eq_mul_inv] at hbound ⊢
  linarith only [hbound]

end RemovableSingularityLean.Weights