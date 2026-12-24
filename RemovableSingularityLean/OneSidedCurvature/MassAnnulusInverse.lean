/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusTail
public import RemovableSingularityLean.OneSidedCurvature.HigherPatchStability
import RemovableSingularityLean.OneSidedCurvature.HigherFromStability
import RemovableSingularityLean.OneSidedCurvature.MassDistributionOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverse moment with the original cap on dyadic annuli

§4 and §6. Apply the higher estimate in the
original chart. The cutoff and tail use the same physical scale,
so one moment constant works on all sufficiently small annuli.
Only relatively compact open windows need a normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

open RemovalCriteria

theorem mass_annulus_inverse {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ δ ∈ Ioo (0:ℝ) η₀,
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {S U : Set E3} {R : ℝ},
    let V := {x : E3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R}
    let W := {x : E3 | R/4 < ‖x‖ ∧ ‖x‖ < 4*R}
    embedded_surface S → proper_in S U → IsOpen U → U ⊆ closedBall 0 (1/2) →
    stationary F S U → stable F S U →
    (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧ ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
    0 < R → R ≤ ρ → W ⊆ U →
    (∫⁻ x in S ∩ V, E (relativeCurvatureRadius S x ^ (-(2 + δ))) ∂μ) ≤ E C * μ (S ∩ W) := by
  obtain ⟨Cs,hCs,hstab⟩ := higher_stability_of_stable hl hb hh hf hell
  obtain ⟨η₀,h₀,h₁,h⟩ := higher_from_stability hl hb hh hf hell hCs
  refine ⟨η₀,h₀,h₁,?_⟩
  intro δ hδ
  obtain ⟨η,hδη,hη⟩ := exists_between hδ.2
  obtain ⟨D,hD,hhi⟩ := h η ⟨hδ.1.trans hδη,hη⟩
  obtain ⟨A,ρ,hA,hρ,htail⟩ := mass_annulus_tail hl hb hh hf hell
    (show 2 < 2 + η by linarith only [hδ.1,hδη]) hD
  obtain ⟨C,hC,hbound⟩ := mass_distribution_on (show 0 < 2 + δ by linarith only [hδ.1])
    (show 2 + δ < 2 + η by linarith only [hδη]) (by norm_num : (0:ℝ) < 1/200) hA.le
  refine ⟨C,ρ,hC,hρ,?_⟩
  intro S U R V W hs hp ho hu hstat hstable hor hr hr' hw
  have hest := hhi hs hp ho hu hstat (hstab hs hp ho hu hstat hstable hor)
  have hpos (x) (hx : x ∈ S ∩ V) : 0 < relativeCurvatureRadius S x := by
    have hx' := hr.trans_le hx.2.1
    exact div_pos (cappedRadius_pos hs (by positivity) hx.1) hx'
  refine hbound hpos (measure_mono (inter_subset_inter_right S ?_)) ?_
  · intro x hx
    exact ⟨by linarith only [hr,hx.1],by linarith only [hr,hx.2]⟩
  exact htail hs hp ho (massStationary.of_open ho hp.1 hstat) hr hr' hw hest

end RemovableSingularityLean.OneSidedCurvature
