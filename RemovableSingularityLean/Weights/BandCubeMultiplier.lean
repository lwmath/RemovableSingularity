/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeDensity
public import RemovableSingularityLean.OrderedLine.WeightMoment
public import RemovableSingularityLean.OrderedLine.ApplyMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common density multiplier on a vertical fiber

§6. Include the optional even factor. Use the actual
capped log average to control the strip without a lower bound for
the normalizer or a moment bound at the current stage.
-/

public section

namespace RemovableSingularityLean.Weights

open Real OrderedLine

theorem band_cube_multiplier {s : Finset ℝ} {m g : ℝ → ℝ} {θ T L J C ξ : ℝ}
    (hm : ∀ i ∈ s, 0 < m i) (hθ : 0 < θ) (ht : 0 < T) (ht' : T ≤ 1)
    (hg : Continuous g) (hs : Function.support g ⊆ Set.Icc (L-J) (L+J))
    (hn : ∀ t, 0 ≤ g t) (hξ : 0 ≤ ξ)
    {a b N f : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N) (hf : 0 ≤ f)
    (c : ℝ) :
    let q := a^2 * (b * N) * f
    let W := atomWeight hm hθ (WithTop.coe_pos.mpr ht) hg hs c
    0 ≤ q ∧ ∀ x ∈ s, ∀ {μ F h : ℝ}, 0 ≤ μ → 0 ≤ h →
      f ≤ h * exp ξ → h ≤ f * exp ξ → -C ≤ F →
      (∀ v : ℝ,
        let ν := a^2 * (b * (m x * exp (c*v) * N))
        (|v-F| ≤ ξ → μ ≤ ν * exp (4*ξ) ∧ ν ≤ μ * exp (3*ξ)) ∧
        ∀ K : ℝ, -K ≤ F → v ≤ L → ν ≤ μ * exp (c*L) * exp (c*K + 2*ξ)) →
      let ν := q * (m x * W x)
      ν ≤ exp (c*L) * exp (c*C + 3*ξ) * (μ*h) ∧
      (|atomPhi hm hθ (WithTop.coe_pos.mpr ht) hg hs x-F| ≤ ξ →
        |ν-μ*h| ≤ (exp (5*ξ)-1)*(μ*h)) := by
  intro q W
  refine ⟨by unfold q; positivity,?_⟩
  intro x hx μ F h hμ hh hf' hh' hF hd ν
  let v := atomPhi hm hθ (WithTop.coe_pos.mpr ht) hg hs x
  let r := a^2 * (b * (m x * exp (c*v) * N))
  have hr : 0 ≤ r := by
    have := hm x hx
    unfold r
    positivity
  have he : ν = r*f := by unfold ν r q W v atomWeight;ring
  have hcap : v ≤ L := by
    rw [show v = _ from atomPhi_eq hm hθ (WithTop.coe_pos.mpr ht) hg hs hx]
    exact logAverage_le_of_cap hm hx hθ ht ht' hg hs hn
  obtain ⟨hgood,hface⟩ := hd v
  constructor
  · rw [he]
    calc
      _ ≤ μ * exp (c*L) * exp (c*C+2*ξ) * (h * exp ξ) :=
        mul_le_mul (hface C hF hcap) hf' hf (by positivity)
      _ = _ := by rw [show c*C+3*ξ = c*C+2*ξ+ξ by ring,exp_add (c*C+2*ξ)]; ring
  intro herr
  obtain ⟨h₁,h₂⟩ := hgood herr
  have h₃ : μ*h ≤ ν * exp (5*ξ) := by
    rw [he]
    calc
      _ ≤ r * exp (4*ξ) * (f * exp ξ) := mul_le_mul h₁ hh' hh (by positivity)
      _ = _ := by rw [show 5*ξ = 4*ξ+ξ by ring,exp_add (4*ξ)]; ring
  have h₄ : ν ≤ μ*h * exp (5*ξ) := by
    rw [he]
    calc
      _ ≤ μ * exp (3*ξ) * (h * exp ξ) := mul_le_mul h₂ hf' hf (by positivity)
      _ = μ*h * exp (4*ξ) := by rw [show 4*ξ = 3*ξ+ξ by ring,exp_add (3*ξ)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have hn' : 0 ≤ exp (5*ξ)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  rcases le_total ν (μ*h) with hle|hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [h₃,mul_le_mul_of_nonneg_left hle hn']
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith only [h₄]

end RemovableSingularityLean.Weights
