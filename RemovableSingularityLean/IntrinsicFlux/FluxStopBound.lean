/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair
import RemovableSingularityLean.IntrinsicFlux.FluxIncomingGap
import Mathlib.Tactic.Positivity

/-!
# Local derivative bounds including neighborhoods of vertices

§5. The inverse angle excludes a
second encounter with the same vertex near the angle in question.
The gap between arrivals controls the speed in this neighborhood.
The bound is local to the fixed fan, with no uniformity claim.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_stop_bound {S : Set E3} {s : E3 → ℝ} {d θ : ℝ} {C : Set (E3 → ℝ)}
    {A : Q → E3 × E3} {T : ℝ → ℝ}
    (hs : embedded_surface S) (hA : MassFlowOn S A (Ioo 0 (2*d)))
    (ht : T θ ∈ Ioo 0 (2*d)) (hc : ContinuousWithinAt T (Icc (-π) π) θ) :
    let y := fun φ => (A (T φ,φ)).1
    let x := y θ
    let e := fun φ => (A (T φ,φ)).2
    x ∈ S → MapsTo y (Icc (-π) π) S →
    (∃ g : E3 → ℝ, g x = θ ∧ ∀ᶠ φ in 𝓝[Icc (-π) π] θ, g (y φ) = φ) →
    C.Finite →
    (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) →
    (∀ᶠ z in 𝓝[S] x, (∃ u ∈ C, s z = u z) ∧ ∀ u ∈ C, ContDiffAt ℝ 2 u z ∧
      ‖gapBaseGradient S u z‖ = 1 ∧ s z ≤ u z) →
    (∀ᶠ z in 𝓝[S] x, ∀ v, v ∈ fluxIncoming S s z ↔
      ∃ u ∈ C, s z = u z ∧ gapBaseGradient S u z = v) →
    (∀ φ ∈ Ioo (-π) π, ¬ fluxVertex S s (y φ) →
      DifferentiableAt ℝ T φ ∧ ‖deriv T φ‖ ≤ ‖deriv y φ‖ ∧
      e φ ∈ fluxIncoming S s (y φ) ∧ ∃ v ∈ fluxIncoming S s (y φ), e φ ≠ v ∧
        ‖e φ - v‖ / 2 * ‖deriv y φ‖ = ‖fderiv ℝ (fun q => (A q).1) (T φ,φ) (0,1)‖) →
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ φ in 𝓝[Icc (-π) π] θ, φ ∈ Ioo (-π) π → φ ≠ θ →
      DifferentiableAt ℝ T φ ∧ ‖deriv T φ‖ ≤ M := by
  intro y x e hx hy hginv hC hu hm ha hspeed
  obtain ⟨g,hg,hg'⟩ := hginv
  let X := fun q => (A q).1
  let j := fun q => ‖fderiv ℝ X q (0,1)‖
  have hc' : ContDiffAt ℝ 1 X (T θ,θ) := (hA _ ht θ).2.fst
  have hj : ContinuousAt j (T θ,θ) :=
    ((hc'.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).norm
  have hpair : Tendsto (fun φ => (T φ,φ)) (𝓝[Icc (-π) π] θ) (𝓝 (T θ,θ)) :=
    (hc.prodMk continuousWithinAt_id).tendsto
  have hyt : Tendsto y (𝓝[Icc (-π) π] θ) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc'.continuousAt.tendsto.comp hpair,
      Filter.Eventually.mono self_mem_nhdsWithin (fun _ h => hy h)⟩
  obtain ⟨ε,hε,hgap⟩ := flux_incoming_gap hs hx hC hu hm ha
  have he := hyt.eventually (flux_isolated hs hx hC hu hm ha)
  have hj' := (hj.tendsto.comp hpair).eventually (gt_mem_nhds (lt_add_one (j (T θ,θ))))
  have hpos : 0 ≤ j (T θ,θ) := norm_nonneg _
  refine ⟨(j (T θ,θ) + 1) / (ε/2),by positivity,?_⟩
  filter_upwards [hg',he,hyt.eventually hgap,hj'] with φ hφ hv hgφ hjφ hi hne
  have hn : ¬ fluxVertex S s (y φ) := by
    intro h
    exact hne (hφ.symm.trans ((congrArg g (hv h)).trans hg))
  obtain ⟨hd,hb,he,v,hw,hn',heq⟩ := hspeed φ hi hn
  refine ⟨hd,hb.trans ((le_div_iff₀ (half_pos hε)).mpr ?_)⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (hgφ _ he _ hw hn') zero_le_two) (norm_nonneg _)).trans (heq.trans_le (le_of_lt hjφ))

end RemovableSingularityLean.IntrinsicFlux
