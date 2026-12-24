/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeMultiplier
public import RemovableSingularityLean.Weights.BandLineTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Applying the line theorem on the actual retained fiber

§6. The mixed first field may be chosen separately
at each interior center. Extend it by zero at the other centers.
Their masses and second fields stay in the list. The physical density
includes the area Jacobian, while the planar constant is frozen.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real OrderedLine MeasureTheory
open scoped ContDiff

theorem band_cube_operator {k : ℝ → ℝ} {ζ θmin A B K : ℝ}
    (hζ : 0 < ζ) (hmin : 0 < θmin) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hk : ContDiff ℝ 1 k) (hs : Function.support k ⊆ Icc (-1) 1)
    (hp : ∀ v, 0 ≤ k v) (hone : ∫ t, k t = 1) :
    ∃ J₀ : ℝ, ∃ hj₀ : 1 ≤ J₀, ∀ J : ℝ, ∀ hj : J₀ ≤ J, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 6 ∧
      ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ {s : Finset ℝ} {m : ℝ → ℝ} {θ T L : ℝ},
      ∀ (hm : ∀ z ∈ s, 0 < m z), ∀ hlo : θmin ≤ θ, θ ≤ 1 → ∀ ht : 0 < T, T ≤ 1 →
      ∀ (d : ℝ → ℝ) (R : ℝ → E3 →L[ℝ] E3) (Z : ℝ → E3)
        (μ h F X O M : ℝ → ℝ) (S : Set ℝ) {a b N f C ε ξ H G : ℝ},
      let g := scaledKernel k L J
      let r := fun x => 1/(d x)^2
      let E := fun x => ((C+2)*ε + S.indicator (fun _ => G*C) x)*r x
      let I := fun (V : ℝ → ℝ) => ∑ x ∈ s, μ x * h x * V x
      0 ≤ b → 0 ≤ N → 0 ≤ f → 4 ≤ C → ε ∈ Icc (0:ℝ) 1 → 0 ≤ ξ →
      exp (5*ξ)-1 ≤ ε → G = exp (c*L)*exp (c*H+3*ξ) → 1 ≤ G →
      (∀ x ∈ s, 0 < d x ∧ (∀ y ∈ s, d x ≤ 2*d y) ∧ ‖R x‖ ≤ K ∧ d x*‖Z x‖ ≤ B ∧
        0 ≤ X x ∧ ‖Z x‖^2 ≤ C*r x ∧ O x ∈ Icc 0 (C*r x) ∧ M x ∈ Icc 0 (C*r x)) →
      (∀ x ∈ s, 0 ≤ μ x ∧ 0 ≤ h x ∧ f ≤ h x*exp ξ ∧ h x ≤ f*exp ξ ∧ -H ≤ F x ∧
        ∀ v : ℝ,
          let ν := a^2 * (b * (m x * exp (c*v) * N))
          (|v-F x| ≤ ξ → μ x ≤ ν * exp (4*ξ) ∧ ν ≤ μ x * exp (3*ξ)) ∧
          ∀ D : ℝ, -D ≤ F x → v ≤ L → ν ≤ μ x * exp (c*L) * exp (c*D + 2*ξ)) →
      (∀ x ∈ s, x ∉ S →
        ∃ Y : ℝ → E3,
          (∀ y ∈ s, y ≠ x → d x * ‖Y y‖ ≤ A) ∧
          (∀ y ∈ s, ∀ z ∈ s, (x < y ∧ x < z) ∨ (y < x ∧ z < x) →
            d x * ‖Y y - Y z‖ ≤ A * |log (|y - x| / |z - x|)|) ∧
          |atomPhi hm (hmin.trans_le hlo) (WithTop.coe_pos.mpr ht)
            (continuous_scaledKernel hk.continuous L J)
            (scaledKernel_support hs (zero_lt_one.trans_le (hj₀.trans hj)) L) x - F x| ≤ ξ ∧
          ‖Z x‖^2 - X x ≤ ε*r x ∧
          O x - ‖Z x - c • interiorAverage s m g θ T Z x‖^2 ≤ ε*r x ∧
          M x - |edgeAverage s m g θ T (fun _ _ y => R x (Y y)) Z x| ≤ ε*r x) →
      I O ≤ (1+ζ*c)^2 * (I X + I E) + I E ∧
      I M ≤ K*A*B*ζ * (4*I r + I E) + I E := by
  classical
  obtain ⟨J₀,hj₀,h⟩ := band_line_transfer hζ hmin hA hB hK hk hs hp hone
  refine ⟨J₀,hj₀,?_⟩
  intro J hj
  obtain ⟨c₀,hc₀,hc',H₀⟩ := h J hj
  refine ⟨c₀,hc₀,hc',?_⟩
  intro c hc hcc s m θ T L hm hlo hθ ht ht' d R Z μ h F X O M S a b N f C ε ξ H G
    g r E I hb hN hf hC hε hξ hξ' heq hG hd hμ hcmp
  rcases s.eq_empty_or_nonempty with h0|hne
  · simp [I,h0]
  obtain ⟨x₀,hx₀,hlo'⟩ := Finset.exists_min_image s d hne
  have hj' := zero_lt_one.trans_le (hj₀.trans hj)
  have hg := continuous_scaledKernel hk.continuous L J
  have hsup := scaledKernel_support hs hj' L
  let q := a^2 * (b*N)*f
  let W := atomWeight hm (hmin.trans_le hlo) (WithTop.coe_pos.mpr ht) hg hsup c
  obtain ⟨hq,hν⟩ := band_cube_multiplier (a := a) (C := H) hm (hmin.trans_le hlo)
    ht ht' hg hsup (scaledKernel_nonneg hp hj' L) hξ hb hN hf c
  choose! Y hY hlip hphi hZ hO hM using hcmp
  let U := fun x => if x ∈ S then (fun _ : ℝ => (0:E3)) else Y x
  have hu (x) (hx : x ∈ s) (y) (hy : y ∈ s) (hy' : y ≠ x) :
      d x*‖U x y‖ ≤ A := by
    by_cases h : x ∈ S
    · simpa only [U,ite_eq_left h,norm_zero,mul_zero] using hA.le
    simpa only [U,ite_eq_right h] using hY x hx h y hy hy'
  have hu' (x) (hx : x ∈ s) (y) (hy : y ∈ s) (z) (hz : z ∈ s)
      (hs' : (x < y ∧ x < z) ∨ (y < x ∧ z < x)) :
      d x*‖U x y-U x z‖ ≤ A * |log (|y - x| / |z - x|)| := by
    by_cases h : x ∈ S
    · simp only [U,ite_eq_left h,sub_zero,norm_zero,mul_zero]
      exact mul_nonneg hA.le (abs_nonneg _)
    simpa only [U,ite_eq_right h] using hlip x hx h y hy z hz hs'
  have hdata := fun x (hx : x ∈ s) =>
    hν x hx (hμ x hx).1 (hμ x hx).2.1 (hμ x hx).2.2.1 (hμ x hx).2.2.2.1
      (hμ x hx).2.2.2.2.1 (hμ x hx).2.2.2.2.2
  have hr (x) (hx : x ∈ s) : ‖R x‖ ≤ K := (hd x hx).2.2.1
  have hz (x) (hx : x ∈ s) : d x*‖Z x‖ ≤ B := (hd x hx).2.2.2.1
  let w := fun x => μ x*h x
  have hw (x) (hx : x ∈ s) : 0 ≤ w x := mul_nonneg (hμ x hx).1 (hμ x hx).2.1
  have main := H₀ c hc hcc hm hne hlo hθ (WithTop.coe_pos.mpr ht) L (hd x₀ hx₀).1 hlo'
    R U Z hr hu hu' hz w X O M S hq hC hε hG
  have hb' (x) (hx : x ∈ s) : d x ≤ 2*d x₀ ∧ 0 ≤ w x ∧ q*(m x*W x) ≤ G*w x ∧
      0 ≤ X x ∧ ‖Z x‖^2 ≤ C*r x ∧ O x ∈ Icc 0 (C*r x) ∧ M x ∈ Icc 0 (C*r x) :=
    ⟨(hd x hx).2.1 x₀ hx₀,hw x hx,by rw [heq];exact (hdata x hx).1,(hd x hx).2.2.2.2⟩
  have hgood (x) (hx : x ∈ s) (h : x ∉ S) :
      |q*(m x*W x)-w x| ≤ ε*w x ∧ ‖Z x‖^2-X x ≤ ε*r x ∧
      O x - ‖Z x - c • interiorAverage s m g θ T Z x‖^2 ≤ ε*r x ∧
      M x - |edgeAverage s m g θ T (fun _ x y => R x (U x y)) Z x| ≤ ε*r x := by
    refine ⟨((hdata x hx).2 (hphi x hx h)).trans
      (mul_le_mul_of_nonneg_right hξ' (hw x hx)),hZ x hx h,hO x hx h,?_⟩
    change M x - |edgeAverage s m g θ T (fun _ _ y => R x (U x y)) Z x| ≤ _
    simpa only [U,ite_eq_right h] using hM x hx h
  obtain ⟨ho,hmix⟩ := main hb' hgood
  have he : I E = ∑ x ∈ s, ((C+2)*ε + S.indicator (fun _ => G*C) x)*(w x*r x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold E w
    exact mul_left_comm _ _ _
  rw [he]
  exact ⟨ho,hmix⟩

end RemovableSingularityLean.Weights
