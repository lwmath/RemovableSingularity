/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLineOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying the face strip when transferring the two line estimates

§6. Apply the ordered-line bounds on the complete list. In the interior
use the density comparison and the error on each field. At the
faces use only the global bounds. Neither estimate requires a bound
on the integral of the inverse squared radius at the output level.
-/

public section

namespace RemovableSingularityLean.Weights

open Real OrderedLine MeasureTheory
open scoped ContDiff

private theorem band_line_charge {α β μ C r ε A u v : ℝ} {S : Set ℝ} {x : ℝ}
    (hμ : 0 ≤ μ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hub : u ≤ C*r)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hbad : α ≤ A*μ)
    (hgood : x ∉ S → α - β ≤ ε*μ ∧ β ≤ 2*μ ∧ u - v ≤ ε*r) :
    α*u ≤ β*v + ((C+2)*ε + S.indicator (fun _ => A*C) x)*(μ*r) := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    have h := (mul_le_mul_of_nonneg_right hbad hu)
    linarith only [h,mul_le_mul_of_nonneg_left hub (mul_nonneg hA hμ),mul_nonneg hβ hv,
      mul_nonneg (mul_nonneg (by positivity : 0 ≤ C+2) hε) (mul_nonneg hμ hr)]
  rw [Set.indicator_of_notMem hx,add_zero]
  obtain ⟨h₁,h₂,h₃⟩ := hgood hx
  linarith only [mul_le_mul_of_nonneg_right h₁ hu,
    mul_le_mul_of_nonneg_left hub (mul_nonneg hε hμ),mul_le_mul_of_nonneg_left h₃ hβ,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hε hr)]

theorem band_line_transfer {k : ℝ → ℝ} {ζ θmin A B K : ℝ}
    (hζ : 0 < ζ) (hmin : 0 < θmin) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Set.Icc (-1) 1)
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) :
    ∃ J₀ : ℝ, ∃ hJ₀ : 1 ≤ J₀, ∀ J : ℝ, ∀ hJ : J₀ ≤ J, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 6 ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ {s : Finset ℝ} {m : ℝ → ℝ} {θ : ℝ} {T : WithTop ℝ},
      ∀ (hm : ∀ z ∈ s, 0 < m z), s.Nonempty → ∀ (hlo : θmin ≤ θ), θ ≤ 1 →
      ∀ (hT : 0 < T) (L : ℝ),
        let g := scaledKernel k L J
        let W := atomWeight hm (hmin.trans_le hlo) hT (continuous_scaledKernel hk.continuous L J)
          (scaledKernel_support hs (zero_lt_one.trans_le (hJ₀.trans hJ)) L) c
        ∀ {D : ℝ} {d : ℝ → ℝ}, 0 < D → (∀ x ∈ s, D ≤ d x) →
        ∀ (R : ℝ → E3 →L[ℝ] E3) (Y : ℝ → ℝ → E3) (Z : ℝ → E3),
          (∀ x ∈ s, ‖R x‖ ≤ K) →
          (∀ x ∈ s, ∀ y ∈ s, y ≠ x → d x * ‖Y x y‖ ≤ A) →
          (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) →
            d x * ‖Y x y - Y x z‖ ≤ A * |log (|y - x| / |z - x|)|) →
          (∀ y ∈ s, d y * ‖Z y‖ ≤ B) →
          ∀ (μ X O M : ℝ → ℝ) (S : Set ℝ) {q C ε G : ℝ},
          let ν := fun x => q * (m x * W x)
          let r := fun x => 1/(d x)^2
          let U := fun x => ‖Z x - c • interiorAverage s m g θ T Z x‖^2
          let V := fun x => |edgeAverage s m g θ T (fun _ x y => R x (Y x y)) Z x|
          let E := ∑ x ∈ s, ((C+2)*ε + S.indicator (fun _ => G*C) x)*(μ x*r x)
          0 ≤ q → 4 ≤ C → ε ∈ Set.Icc (0:ℝ) 1 → 1 ≤ G →
          (∀ x ∈ s, d x ≤ 2*D ∧ 0 ≤ μ x ∧ ν x ≤ G*μ x ∧ 0 ≤ X x ∧
            ‖Z x‖^2 ≤ C*r x ∧ O x ∈ Set.Icc 0 (C*r x) ∧ M x ∈ Set.Icc 0 (C*r x)) →
          (∀ x ∈ s, x ∉ S → |ν x-μ x| ≤ ε*μ x ∧ ‖Z x‖^2 - X x ≤ ε*r x ∧
            O x - U x ≤ ε*r x ∧ M x - V x ≤ ε*r x) →
          (∑ x ∈ s, μ x * O x) ≤ (1+ζ*c)^2 * ((∑ x ∈ s, μ x * X x) + E) + E ∧
          (∑ x ∈ s, μ x * M x) ≤ K*A*B*ζ * (4*(∑ x ∈ s, μ x*r x) + E) + E := by
  obtain ⟨J₀,hJ₀,h⟩ := band_line_operator hζ hmin hA hB hK hk hs hp hone
  refine ⟨J₀,hJ₀,?_⟩
  intro J hJ
  obtain ⟨c₀,hc₀,hc₁,h'⟩ := h J hJ
  refine ⟨c₀,hc₀,hc₁,?_⟩
  intro c hc hc' s m θ T hm hne hlo hθ hT L g W D d hD hd R Y Z hR hY hlip hZ
    μ X O M S q C ε G ν r U V E hq hC hε hG hb hgood
  obtain ⟨hop,hmix⟩ := h' c hc hc' hm hne hlo hθ hT L hD hd R Y Z hR hY hlip hZ
  let w := fun x => m x * W x
  have hw (x) (hx : x ∈ s) : 0 ≤ w x := mul_nonneg (hm x hx).le
    (atomWeight_pos hm (hmin.trans_le hlo) hT (continuous_scaledKernel hk.continuous L J)
      (scaledKernel_support hs (zero_lt_one.trans_le (hJ₀.trans hJ)) L) c x).le
  have hv (x) (hx : x ∈ s) : 0 ≤ ν x := mul_nonneg hq (hw x hx)
  have hr (x) : 0 ≤ r x := by unfold r; positivity
  have hC' : 0 ≤ C := by linarith only [hC]
  have hG' : 0 ≤ G := zero_le_one.trans hG
  have hin (f g : ℝ → ℝ) (h₁ : ∀ x ∈ s, 0 ≤ f x ∧ 0 ≤ g x ∧ f x ≤ C*r x)
      (h₂ : ∀ x ∈ s, x ∉ S → f x - g x ≤ ε*r x) :
      q * (∑ x ∈ s, w x * f x) ≤ (∑ x ∈ s, μ x * g x) + E := by
    unfold E
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← mul_assoc]
    obtain ⟨_,hμ,hν,_⟩ := hb x hx
    obtain ⟨hf,hg,hf'⟩ := h₁ x hx
    exact band_line_charge hμ (hr x) hC' hε.1 hf hg hf' hμ hG' hν fun hs' =>
      ⟨(abs_le.mp (hgood x hx hs').1).2,by linarith only [hμ],h₂ x hx hs'⟩
  have hout (f g : ℝ → ℝ) (h₁ : ∀ x ∈ s, f x ∈ Set.Icc 0 (C*r x) ∧ 0 ≤ g x)
      (h₂ : ∀ x ∈ s, x ∉ S → f x - g x ≤ ε*r x) :
      (∑ x ∈ s, μ x * f x) ≤ q * (∑ x ∈ s, w x * g x) + E := by
    unfold E
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← mul_assoc]
    have hμ := (hb x hx).2.1
    obtain ⟨⟨hf,hf'⟩,hg⟩ := h₁ x hx
    refine band_line_charge hμ (hr x) hC' hε.1 hf hg hf' (hv x hx) hG'
      (le_mul_of_one_le_left hμ hG) fun hs' => ?_
    have h₃ := abs_le.mp (hgood x hx hs').1
    exact ⟨by linarith only [h₃],by linarith only [h₃,mul_le_mul_of_nonneg_right hε.2 hμ],
      h₂ x hx hs'⟩
  constructor
  · have h₁ := hin (fun x => ‖Z x‖^2) X (fun x hx =>
      ⟨sq_nonneg _,(hb x hx).2.2.2.1,(hb x hx).2.2.2.2.1⟩) (fun x hx h => (hgood x hx h).2.1)
    have h₂ := hout O U (fun x hx => ⟨(hb x hx).2.2.2.2.2.1,sq_nonneg _⟩)
      (fun x hx h => (hgood x hx h).2.2.1)
    have ho : √(∑ x ∈ s, w x * U x) ≤ (1+ζ*c)*√(∑ x ∈ s, w x * ‖Z x‖^2) := hop
    have hu := pow_le_pow_left₀ (sqrt_nonneg _) ho 2
    rw [sq_sqrt (Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)),
      mul_pow,sq_sqrt (Finset.sum_nonneg fun x hx => mul_nonneg (hw x hx) (sq_nonneg _))] at hu
    refine h₂.trans (add_le_add_left ?_ _)
    refine (mul_le_mul_of_nonneg_left hu hq).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  have hu (x) (hx : x ∈ s) : 1/D^2 ≤ 4*r x := by
    have hx' := hD.trans_le (hd x hx)
    unfold r
    field_simp
    nlinarith only [hx',(hb x hx).1]
  have h₁ := hin (fun _ => 1/D^2) (fun x => 4*r x) (fun x hx =>
    ⟨by positivity,mul_nonneg (by norm_num) (hr x),
      (hu x hx).trans (mul_le_mul_of_nonneg_right hC (hr x))⟩)
    (fun x hx _ => (sub_nonpos.mpr (hu x hx)).trans (mul_nonneg hε.1 (hr x)))
  have h₂ := hout M V (fun x hx => ⟨(hb x hx).2.2.2.2.2.2,abs_nonneg _⟩)
    (fun x hx h => (hgood x hx h).2.2.2)
  rw [← Finset.sum_mul,show (∑ x ∈ s, μ x * (4*r x)) = 4*(∑ x ∈ s, μ x*r x) from by
    rw [Finset.mul_sum];exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _] at h₁
  refine h₂.trans (add_le_add_left ?_ _)
  refine (mul_le_mul_of_nonneg_left hmix hq).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ K*A*B*ζ))
  unfold w
  ring

end RemovableSingularityLean.Weights
