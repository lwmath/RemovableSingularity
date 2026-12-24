/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OrderedLine.ApplyLine
public import RemovableSingularityLean.Weights.BandSameLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Both ordered-line estimates on the vertical line in the fixed inner product

§6. The bounded linear map at each center
allows the change of inner product and the additional skew pairing.
The scales are chosen before the cube, the lower radius and the list.
-/

public section

namespace RemovableSingularityLean.Weights

open Real OrderedLine MeasureTheory
open scoped ContDiff

theorem band_line_operator {k : ℝ → ℝ} {ζ θmin A B K : ℝ}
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
          √(∑ x ∈ s, m x * W x * ‖Z x - c • interiorAverage s m g θ T Z x‖ ^ 2) ≤
            (1 + ζ * c) * √(∑ x ∈ s, m x * W x * ‖Z x‖ ^ 2) ∧
          ∑ x ∈ s, m x * W x * |edgeAverage s m g θ T (fun _ x y => R x (Y x y)) Z x| ≤
            (K*A/D) * (B/D) * ζ * ∑ x ∈ s, m x * W x := by
  obtain ⟨J₀,hJ₀,H⟩ := exists_line_scales hζ (by norm_num : (0:ℝ) ≤ 1)
    hmin hk hs hp hone
  refine ⟨J₀,hJ₀,?_⟩
  intro J hJ
  obtain ⟨c₀,hc₀,hc₁,H'⟩ := H J hJ
  refine ⟨c₀,hc₀,hc₁,?_⟩
  intro c hc hc' s m θ T hm hne hlo hθ hT L g W D d hD hd R Y Z hR hY hLip hZ
  obtain ⟨hop,hmix⟩ := H' c hc hc' (F := E3) hm hne hlo hθ hT L
  have hb (x) (hx : x ∈ s) (v : E3) {r : ℝ} (h : d x * ‖v‖ ≤ A*r) :
      ‖R x v‖ ≤ K*A/D*r := by
    refine ((R x).le_of_opNorm_le (hR x hx) _).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hD]
    have H₀ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (hd x hx) (norm_nonneg v)).trans h) hK.le
    linarith only [H₀]
  refine ⟨hop Z,hmix (by positivity : 0 < K*A/D) (div_pos hB hD)
    (fun _ x y => R x (Y x y)) Z (fun _ _ _ _ _ => stronglyMeasurable_const) ?_ ?_ ?_⟩
  · intro x hx y hy hyx _
    simpa only [mul_one] using hb x hx (Y x y) (r := 1) (by rw [mul_one];exact hY x hx y hy hyx)
  · intro x hx y hy z hz h _
    rw [← map_sub,mul_one]
    exact hb x hx _ (hLip x hx y hy z hz h)
  intro y hy
  exact (le_div_iff₀' hD).mpr ((mul_le_mul_of_nonneg_right (hd _ hy)
    (norm_nonneg _)).trans (hZ _ hy))

end RemovableSingularityLean.Weights
