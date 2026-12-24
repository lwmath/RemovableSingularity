/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandLinePullback
public import RemovableSingularityLean.Weights.BandLineLip
import Mathlib.Tactic.Linarith

/-!
# The vertical-line field for one atom

§6. Both counts see the actual height differential
on every contributing label. The full list satisfies the hypothesis
on same-side differences in the ordered-line theorem.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Real OrderedLine LocalGeometry OneSidedCurvature RemovalCriteria

theorem band_line_atom {S : Set E3} {x c e : E3} {a p t q : ℝ} {u : Fin 3 → ℝ}
    {F : Set ℝ} {r : ℝ} {f τ : ℝ → ℝ}
    {M A C σ : ℝ} {δ : ℕ → ℝ} {l : ℕ}
    {P n : E3 → E3} {s : Finset ℝ} {h : ℝ → E3 → ℝ}
    (hframe : bandFrame S M δ l x P n s h)
    (hc : 0 < ‖c‖) (hx : 0 < ‖x‖) (hp : 0 < p) (hsmall : 2*exp 1*p ≤ 1/2)
    (hxc : bandCube p t u x = bandCube p t u c) (ha : 0 < a)
    (hr : r ∈ F) (hf : StrictMonoOn f F) (ht : StrictMonoOn τ F) (ht₀ : τ r = 0)
    (hq : 2*q + 4*exp 1*p ≤ 1/4)
    (hgap : ∀ i ∈ F, ∀ j ∈ F, i < j →
      |(τ j-τ i)-(f j-f i)| ≤ q*(f j-f i))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hσ : |σ| = 1) (hn : e = σ • n x)
    (hh : ∀ i ∈ F, x + (a*τ i) • e ∈ S) :
    let T := bandLength (δ (l+1)*M)
    let d := relativeCurvatureRadius S x
    let Y := fun v => bandRaise x (bandHeightForm P h x v)
    let z := fun i => a*f i/‖c‖
    let v := fun i => a*τ i/‖x‖
    (∀ i ∈ s, i ≠ 0 → d * ‖Y i‖ ≤ A) →
    (∀ i ∈ s, ∀ j ∈ s, 0 < i*j → |i| < |j| →
      d * ‖Y j - Y i‖ ≤ C * min 1 |log (|i|/|j|)|) →
    ∃ Z : ℝ → E3,
      (∀ i ∈ F, i ≠ r →
        (|v i| ≤ T ∨ ∃ (b : Bias) (t : ℝ), 0 ≤ t ∧ t ≤ T ∧
          z r - b.val*t ≤ z i ∧ z i ≤ z r + (1-b.val)*t) →
        σ*v i ∈ s ∧ Z (z i) = Y (σ*v i)) ∧
      (∀ y, d * ‖Z y‖ ≤ A) ∧
      ∀ y ∈ z '' F, ∀ w ∈ z '' F, (z r < y ∧ z r < w) ∨ (y < z r ∧ w < z r) →
        d * ‖Z y - Z w‖ ≤ 3*C * |log (|y-z r| / |w-z r|)| := by
  intro T d Y z v hY hLip
  let g := fun y => a*τ (Function.invFunOn z F y)/‖x‖
  obtain ⟨hz,he,h₀,hm,hg⟩ := band_line_pullback hc hx hp hsmall hxc ha hr hf ht ht₀ hq hgap
  have H := band_line_normal_label hframe hx hσ hn hh z g he
  have hr' : z r ∈ z '' F := mem_image_of_mem z hr
  obtain ⟨Z,hZ,hB,hL⟩ := band_line_lip hframe hA hC hσ hr' h₀ hm hg H hY hLip
  refine ⟨Z,?_,hB,hL⟩
  intro i hi hir hi'
  have hi₀ : z i ∈ z '' F := mem_image_of_mem z hi
  have hne : z i ≠ z r := fun h => hir (hz.injOn hi hr h)
  have he' : g (z i) = v i := he i hi
  have hT : |g (z i)| ≤ T := by
    rcases hi' with h|⟨b,t,ht,hT,hl,hu⟩
    · rwa [he']
    have hv := hg (z r) hr' (z i) hi₀
    rw [h₀,sub_zero] at hv
    have H' := band_line_active b ht hT (z := z i-z r)
      ⟨by linarith only [hl],by linarith only [hu]⟩ hv
    linarith only [H',ht,hT]
  rw [← he']
  exact ⟨H _ hi₀ hT,hZ _ hi₀ hne hT⟩

end RemovableSingularityLean.Weights
