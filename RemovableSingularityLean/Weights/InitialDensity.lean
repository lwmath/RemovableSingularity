/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.InitialTail
public import RemovableSingularityLean.Weights.InitialGradient
import Mathlib.Tactic.Linarith

/-!
# The first probability density

§6. The subsequence is independent of ε, the padding
and the allowed error in the normalization exponent. All estimates
use the density normalized on the original band.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real RemovalCriteria MeasureTheory Set
open scoped Topology ENNReal

open Metric
local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open LocalGeometry

theorem initial_density {S : Set E3} {α : ℝ} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hb : IsBoundedUnder (· ≤ ·) atTop (dyadicRate (growthArea S)))
    (ha : limsup (dyadicRate (growthArea S)) atTop = α) (hα : 0 < α) (hα' : α < 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (dyadicRate (growthArea S) ∘ j) atTop (𝓝 α) ∧
      ∀ ε : ℝ, 0 < ε → ∀ b : ℝ, ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop,
        let M := initialScale (j i)
        let W := initialWeight S α ε M
        0 < initialMass S α ε M ∧
        exp (-γ * M) ≤ (initialMass S α ε M)⁻¹ ∧
        (initialMass S α ε M)⁻¹ ≤ exp (γ * M) ∧
        IntegrableOn W (S ∩ initialBand M 0) radialMeasure ∧
        (∫ x in S ∩ initialBand M 0, W x ∂radialMeasure) = 1 ∧
        (∀ x ∈ S, 0 < W x ∧
          ‖‖x‖ • gapBaseGradient S (fun y => log (W y)) x -
            α • (‖x‖ • gapBaseGradient S (fun y => log ‖y‖) x)‖ ≤ ε) ∧
        ∀ A : Set E3, MeasurableSet A → A ⊆ initialBand M b →
          IntegrableOn W (S ∩ A) radialMeasure ∧
          ((∀ x ∈ A, M / 4 ≤ |logRadius x - M|) →
            (∫ x in S ∩ A, W x ∂radialMeasure) ≤ exp (-ε * M / 5)) ∧
          ∀ d : ℝ, (∀ x ∈ A, d ≤ |logRadius x - M|) →
            (∫ x in S ∩ A, W x ∂radialMeasure) ≤ exp (ε * M / 20 - ε * d) := by
  obtain ⟨j,hj,ht,h⟩ := initial_normalizers hs hp hb ha hα hα'
  refine ⟨j,hj,ht,?_⟩
  intro ε he b γ hg
  have hm := initial_scale_top.comp hj.tendsto_atTop
  filter_upwards [h ε he γ hg, h ε he (ε / 40) (by positivity),
    hm.eventually (initial_tail hs hp hb ha hα' he b)] with i hi hi' htail
  intro M W
  obtain ⟨hint,hpos,hl,hu⟩ := hi
  obtain ⟨hiw,hw⟩ := initial_probability hs hint hpos
  refine ⟨hpos,hl,hu,hiw,hw,?_,?_⟩
  · intro x hx
    have hn : x ≠ 0 := (hp.1 hx).2
    exact ⟨mul_pos (mul_pos (inv_pos.mpr hpos)
      (rpow_pos_of_pos (norm_pos_iff.mpr hn) α)) (exp_pos _),initial_gradient hs hx hn he.le hpos⟩
  · intro A hA hsub
    obtain ⟨hiA,hbound⟩ := htail hpos hi'.2.2.2 A hA hsub
    refine ⟨hiA,fun hd => (hbound (M/4) hd).trans_eq ?_,hbound⟩
    change exp (ε * M / 20 - ε * (M / 4)) = exp (-ε * M / 5)
    congr 1
    ring

end RemovableSingularityLean.Weights
