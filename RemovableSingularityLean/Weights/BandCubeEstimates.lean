/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeTotal
public import RemovableSingularityLean.Weights.BandCubeCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the operator and mixed bounds from the retained cubes

§6. The coefficient of the face loss may depend on
previous moments. Only the threshold for M uses that coefficient.
The error on the norm carries a factor c, fixed before M.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real Filter MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal Topology

local notation "μ" => surfaceMeasure E3

private theorem band_cube_pay {a b c ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ {X O M R H L : ℝ}, 0 ≤ X → 0 ≤ R →
      H ≤ t*R → L ≤ t →
      O ≤ a^2*(X + H) + H + L → M ≤ b*(4*R + H) + H + L →
      √O ≤ a*√X + c*ε*(1+√R) ∧ M ≤ (4*b+ε)*R + ε := by
  let t := min ε ((c*ε)^2)/(1+a^2+b)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(1+a^2+b) = min ε ((c*ε)^2) := div_mul_cancel₀ _ (by positivity)
  have hv := he.trans_le (min_le_left _ _)
  have hv' := he.trans_le (min_le_right _ _)
  have ht₁ : t ≤ ε := by linarith only [hv,mul_nonneg ht.le hb,mul_nonneg ht.le (sq_nonneg a)]
  have ht₂ : t ≤ (c*ε)^2 := by
    linarith only [hv',mul_nonneg ht.le hb,mul_nonneg ht.le (sq_nonneg a)]
  refine ⟨t,ht,?_⟩
  intro X O M R H L hx hr hh hl ho hm
  constructor
  · apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,mul_pow,sq_sqrt hx,mul_pow (c*ε),add_sq,sq_sqrt hr]
    linarith only [ho,hh,hl,ht₂,mul_le_mul_of_nonneg_left hh (sq_nonneg a),
      mul_le_mul_of_nonneg_right hv' hr,mul_nonneg (mul_nonneg ht.le hb) hr,
      show 0 ≤ 2*(a*√X)*(c*ε*(1+√R)) by positivity,show 0 ≤ (c*ε)^2*√R by positivity]
  linarith only [hm,hh,hl,ht₁,mul_le_mul_of_nonneg_left hh hb,
    mul_le_mul_of_nonneg_right hv hr,mul_nonneg (mul_nonneg ht.le (sq_nonneg a)) hr]

theorem band_cube_estimates {δ c η K C ζ β ε : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hη : η < 1) (hc' : c < (1/1000)*η/8)
    (hK : 0 < K) (hC : 0 < C) (hζ : 0 < ζ) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧ ∀ F : ℝ, 0 ≤ F → ∀ᶠ m : ℝ in atTop,
    let p := bandIntermediate (δ*m)
    let T := bandLength (δ*m)
    let G := exp (c*(δ*m))*F
    ∀ {S A B : Set E3} {W P q X O M : E3 → ℝ} {τ t : ℝ} {u : Fin 3 → ℝ}
      {s : Finset (ℤ × (Fin 3 → ℤ))},
    embedded_surface S → MeasurableSet A → A ⊆ S → MeasurableSet B →
    (∀ x ∈ A, 0 ≤ relativeCurvatureRadius S x) →
    (∀ x ∈ A, 0 ≤ W x * P x) →
    (∀ x ∈ A, K⁻¹ ≤ q x ∧ q x ≤ K) → 0 ≤ τ → τ ≤ ξ →
    let Q := bandCube p t u
    let V := {z | Q z ∈ s}
    let D := fun l => S ∩ {z | Q z = l}
    let ν := bandCubeMass S A W P
    let w := A.indicator (fun x => ‖x‖ ^ (-2 : ℝ) * P x * W x)
    let r := fun x => 1 / (relativeCurvatureRadius S x)^2
    let E := fun x => ((C+2)*ξ + B.indicator (fun _ => G*C) x)*r x
    let I := fun U (f : E3 → ℝ) => ∫ x in U, (w x*q x)*f x ∂μ
    IsFiniteMeasure ν → ν Vᶜ ≤ ENNReal.ofReal τ + ENNReal.ofReal τ →
    ν.real B ≤ 24*(2*T/p)*ν.real univ →
    AEStronglyMeasurable (fun x => w x*r x) ((μ).restrict S) →
    AEStronglyMeasurable (fun x => (w x*q x)*r x) ((μ).restrict S) →
    IntegrableOn (fun x => (w x*q x)*X x) S μ →
    IntegrableOn (fun x => (w x*q x)*O x) S μ →
    IntegrableOn (fun x => (w x*q x)*M x) S μ →
    (∀ x ∈ S, 0 ≤ X x) → (∀ x ∈ S \ V, O x ≤ C*r x ∧ M x ≤ C*r x) →
    (∀ l ∈ s,
      I (D l) O ≤ (1+ζ*c)^2 * (I (D l) X + I (D l) E) + I (D l) E ∧
      I (D l) M ≤ β * (4 * I (D l) r + I (D l) E) + I (D l) E) →
    √(I S O) ≤ (1+ζ*c)*√(I S X) + c*ε*(1+√(I S r)) ∧
    I S M ≤ (4*β+ε)*I S r + ε := by
  obtain ⟨v,hv,hpay⟩ := band_cube_pay (by positivity : 0 ≤ 1+ζ*c) hβ hc hε
  let ξ := min 1 (min (v/(2*(C+2))) (v/(2*C*K)))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ₁ : (C+2)*ξ ≤ v/2 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*(C+2))).mp
      ((min_le_right _ _).trans (min_le_left _ _) : ξ ≤ v/(2*(C+2)))
    linarith only [H]
  have hξ₂ : ξ*(2*C*K) ≤ v := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _) : ξ ≤ v/(2*C*K))
  refine ⟨ξ,hξ,min_le_left _ _,?_⟩
  intro F hF
  have hl := (band_scale_limits (δ' := 0) hδ zero_lt_one hη hc' (by norm_num)).2.1
  have hlim := hl.const_mul (48*F*C*K^2)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hv))] with m hsmall
  intro p T G S A B W P q X O M τ t u s hs hA ha hB hd hw hq hτ hτ' Q V D ν w r E I
    hf htail hface hm hm' hX hO hM hx hb hline
  have hp : 0 < p := by unfold p; rw [band_intermediate];exact exp_pos _
  have ht : 0 < T := exp_pos _
  have hG : 0 ≤ G := mul_nonneg (exp_pos _).le hF
  have hV : MeasurableSet V := (band_cube_measurable p t u) s.measurableSet
  obtain ⟨hr,hlost,hstrip⟩ := band_cube_charge hA ha hB hV hd hw hK hτ (by positivity :
    0 ≤ 24*(2*T/p)) hq hf htail hface hm hm'
  have hn (x) : 0 ≤ w x*q x := by
    unfold w
    by_cases h : x ∈ A
    · rw [indicator_of_mem h,mul_assoc _ (P x) (W x),mul_comm (P x)]
      exact mul_nonneg (mul_nonneg (rpow_nonneg (norm_nonneg _) _) (hw x h))
        ((inv_pos.mpr hK).le.trans (hq x h).1)
    rw [indicator_of_notMem h,zero_mul]
  have hr' (x) : 0 ≤ r x := by unfold r; positivity
  have hr₀ : 0 ≤ I S r := integral_nonneg fun x => mul_nonneg (hn x) (hr' x)
  have hx₀ : 0 ≤ I S X := setIntegral_nonneg (measurableSet_gap_surface hs)
    fun x h => mul_nonneg (hn x) (hx x h)
  obtain ⟨ho,hmix⟩ := band_cube_total hs p t u s hB (fun x => w x*q x) X O M r
    (sq_nonneg _) hβ hC.le hG hξ.le hX hO hM hr
    (fun x h => ⟨hn x,hx x h,hr' x⟩) hb hline
  refine hpay hx₀ hr₀ ?_ ?_ ho hmix
  · have hs' : G*C*(K^2*(24*(2*T/p))) ≤ v/2 := by
      unfold G
      exact (show exp (c*(δ*m))*F*C*(K^2*(24*(2*T/p))) =
        48*F*C*K^2*(exp (c*(δ*m))*T/p) by ring).trans_le hsmall.le
    change I (S ∩ B) r ≤ K^2*(24*(2*T/p))*I S r at hstrip
    change (C+2)*ξ*I S r + G*C*I (S ∩ B) r ≤ v*I S r
    linarith only [mul_le_mul_of_nonneg_left hstrip (mul_nonneg hG hC.le),
      mul_le_mul_of_nonneg_right hs' hr₀,mul_le_mul_of_nonneg_right hξ₁ hr₀]
  change I (S \ V) r ≤ 2*K*τ at hlost
  change C*I (S \ V) r ≤ v
  linarith only [mul_le_mul_of_nonneg_left hlost hC.le,
    mul_le_mul_of_nonneg_right hτ' (by positivity : 0 ≤ 2*C*K),hξ₂]

end RemovableSingularityLean.Weights
