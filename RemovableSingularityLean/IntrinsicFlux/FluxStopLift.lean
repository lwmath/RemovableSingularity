/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair

/-!
# Recovering the angle at the seam

§5. Use the inverse centered at the positive
representative, then subtract the translation. A second occurrence
of the vertex is excluded even at the left endpoint.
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

theorem flux_stop_lift {A : Q → E3 × E3} {T : ℝ → ℝ} {S : Set E3} {s : E3 → ℝ}
    {θ φ d : ℝ} {G : E3 → Q}
    (hc : ContinuousWithinAt T (Icc (-π) π) θ) (ht : T θ ∈ Ioo 0 (2*d))
    (hper : ∀ t ∈ Ioo 0 (2*d), ∀ u, A (t,u) = A (t,u + (φ - θ)))
    (hG : FluxAngleChart S s A (T θ,φ) G) :
    let y := fun ψ => (A (T ψ,ψ)).1
    ∃ g : E3 → ℝ, g (y θ) = θ ∧ ∀ᶠ ψ in 𝓝[Icc (-π) π] θ, g (y ψ) = ψ := by
  intro y
  have he : θ + (φ - θ) = φ := by abel
  have hpair : Tendsto (fun ψ => (T ψ,ψ + (φ - θ))) (𝓝[Icc (-π) π] θ) (𝓝 (T θ,φ)) := by
    have hu := (hc.prodMk (continuousWithinAt_id.add_const (φ - θ))).tendsto
    simpa only [id_eq,he] using hu
  refine ⟨fun x => (G x).2 - (φ - θ),?_,?_⟩
  · dsimp only [y]
    rw [hper _ ht,he,hG.1]
    abel
  filter_upwards [hc.eventually (isOpen_Ioo.eventually_mem ht),hpair.eventually hG.2.2.1]
    with ψ hψ h
  dsimp only [y]
  rw [hper _ hψ,h,add_sub_cancel_right]

end RemovableSingularityLean.IntrinsicFlux
