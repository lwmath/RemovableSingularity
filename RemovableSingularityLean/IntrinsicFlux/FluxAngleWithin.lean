/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxAnglePair
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Angular derivative on a measurable part of an interface arc

§5. An angle label need only be continuous
on the selected part. The time there is the shifted radius minus
a fixed offset. The polar left inverse identifies the label locally
with a differentiable function, even on a piece with empty interior.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

theorem flux_angle_within {S : Set E3} {s : E3 → ℝ} {A : Q → E3 × E3}
    {T α : ℝ → ℝ} {γ : ℝ → E3} {G : E3 → Q} {I : Set ℝ} {t l : ℝ}
    (ht : t ∈ I) (hc : ContinuousWithinAt α I t) (hg : DifferentiableAt ℝ γ t)
    (hs : ContinuousAt (s ∘ γ) t)
    (hact : ∀ u ∈ I, (A (T (α u),α u)).1 = γ u ∧ s (γ u) = l + T (α u))
    (hG : FluxAngleChart S s A (T (α t),α t) G) :
    HasDerivWithinAt α (deriv (fun u => (G (γ u)).2) t) I t := by
  let w := fun u => (s (γ u) - l,α u)
  have he (u) (h : u ∈ I) : w u = (T (α u),α u) := by
    unfold w
    rw [(hact u h).2,add_sub_cancel_left]
  have hw : ContinuousWithinAt w I t :=
    (hs.continuousWithinAt.sub continuousWithinAt_const).prodMk hc
  obtain ⟨_,hgd,hi,_⟩ := hG
  have hd : ContDiffAt ℝ 1 G (γ t) := (hact t ht).1 ▸ hgd
  have hdiff : DifferentiableAt ℝ (fun u => (G (γ u)).2) t :=
    ((hd.differentiableAt one_ne_zero).comp t hg).snd
  refine hdiff.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
  · have hh : Tendsto w (𝓝[I] t) (𝓝 (T (α t),α t)) := (he t ht) ▸ hw.tendsto
    filter_upwards [hh.eventually hi,self_mem_nhdsWithin] with u hu h
    rw [he u h,(hact u h).1] at hu
    exact (congrArg Prod.snd hu).symm

end RemovableSingularityLean.IntrinsicFlux
