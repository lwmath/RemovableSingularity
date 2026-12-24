/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnGraph
public import RemovableSingularityLean.LocalGeometry.Frozen.GapLemma
import Mathlib.Tactic.Linarith

/-!
# The logarithmic gap estimate for an actual return graph

§5 and the general gap test. Fix the permissible defect before the family of
graphs. The same stationary surface supplies both sheets. The cutoff
is still arbitrary here, subject to the gap lemma's support condition.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist


theorem flux_turn_gap {ρ l : ℝ} (hρ : 0 < ρ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ δ₀ C : ℝ, δ₀ ∈ Ioc (0:ℝ) (1/1000000) ∧ 0 < C ∧
    ∀ (G : E3 × E3 → ℝ) (W : Set E3),
      IsOpen W →
      (∀ y z : E3, ∀ t : ℝ, G (y, t • z) = |t| * G (y, z)) →
      (∀ y ∈ W, ∀ z : E3, z ≠ 0 → ContDiffAt ℝ 3 G (y, z)) →
      (∀ y ∈ W, ∀ n : E3, ‖n‖ = 1 →
        (l ≤ G (y, n) ∧ G (y, n) ≤ l⁻¹) ∧
        mixed_derivatives_bounded (N := E3) (fun u v => G (u, v)) y n l⁻¹ ∧
        ∀ w : E3, ⟪n, w⟫ = 0 →
          l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => G (y, z))) n w w) →
    ∀ {S V K P Y Ω : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
      {ν : E3 → E3} {F : ℝ → E3 → E3 → Prop} {D₁ : E3 → ℝ≥0∞} {δ c b : ℝ},
      stationary (fun y v => G (y,v)) S Ω →
      (∀ p ∈ S ∩ closedBall (0:E3) (1/2), Ω ∈ 𝓝 p ∧ ball p (2*ρ) ⊆ W) →
      embedded_surface S → FluxTurnSelection S V K H d k P A T →
      K ⊆ ball (0 : E3) (1/4) →
      (∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
        ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y)) →
      let s := fluxRadius S P d k
      let U := fluxTurnDomain S Y s b
      FluxTurnEnds S V Y ν s F D₁ δ c → δ ∈ Ioc (0:ℝ) δ₀ →
      b ∈ Ioc (0:ℝ) (1/8) → 3*b ≤ δ → 3*b ≤ c →
      ∃ f : E3 → ℝ, FluxSheetHeight S Y ν s F b f ∧
        let w := fun z => f z • ν z
        ∀ φ : E3 → ℝ, (∃ J, LipschitzOnWith J φ U) → HasCompactSupport (U.domRestrict φ) →
          let R := fun y => ‖gapBaseGradient U φ y‖ ^ 2 + (1 + gapBaseCurvature U y ^ 2) * φ y ^ 2
          let Z := fun y => φ y ^ 2 * ‖gapLogGradient U w y‖ ^ 2
          IntegrableOn R U (surfaceMeasure E3) ∧ IntegrableOn Z U (surfaceMeasure E3) ∧
          (∫ y in U, Z y ∂surfaceMeasure E3) ≤ C * ∫ y in U, R y ∂surfaceMeasure E3 := by
  obtain ⟨ε,C,hε,hC,hgap⟩ := gaplemma hρ hl hl'
  refine ⟨min (1/1000000) (ε/842),C,⟨lt_min (by norm_num) (by linarith),min_le_left _ _⟩,hC,?_⟩
  intro G W ho hhom hreg hell S V K P Y Ω H d k A T ν F D₁ δ c b hstat hm hs hsel hK hν
    s U hY hδ hb hsmall hc
  obtain ⟨hδ',hδε⟩ := le_min_iff.mp hδ.2
  obtain ⟨f,hf,_,hu,_,hw,hn,hcomp,hm',hbound⟩ :=
    flux_turn_graph hs hsel hK hν hY ⟨hδ.1,hδ'⟩ hb hsmall hc
  refine ⟨f,hf,hgap G W ho hhom hreg hell S Ω U _ hstat hu
    (fun p hp => (hm p ⟨hu hp,(hm' p hp).1⟩).1)
    (fun p hp => (hm p ⟨hu hp,(hm' p hp).1⟩).2) hw hn hcomp ?_ ?_⟩
  · intro p hp
    exact ⟨S,Ω,hstat,(hm _ (hm' p hp).2).1,
      eventually_mem_nhdsWithin.mono fun z hz => (hm' z hz).2.1⟩
  · intro p hp
    exact (hbound p hp).2.2.trans (by linarith)

end RemovableSingularityLean.IntrinsicFlux
