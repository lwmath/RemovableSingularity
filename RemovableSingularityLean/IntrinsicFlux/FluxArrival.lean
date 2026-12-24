/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFan
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Values and gradients of a shifted time branch

§5. Each local competitor comes from an actual unit geodesic.
The cost is an upper support for the minimum even when this particular
segment is no longer minimizing.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real
local notation "Q" => ℝ × ℝ

/-- A time branch represented by a geodesic from p, with its terminal velocity. -/
@[expose] def fluxArrival (S : Set E3) (d k : ℝ) (p : E3) (u : E3 → ℝ) (x : E3) : Prop :=
  ∃ (δ T : ℝ) (γ V : ℝ → E3), 0 < δ ∧ T ∈ Ioo 0 (2*d) ∧
    (∀ t ∈ Ioo (-δ) (2*d), MassUnitAt S γ V t) ∧ γ 0 = p ∧ γ T = x ∧
    u x = k * R S d p / 20 + T ∧ gapBaseGradient S u x = V T

theorem flux_arrival_bound {S P : Set E3} {p x : E3} {u : E3 → ℝ} {d k : ℝ}
    (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k) (hp : p ∈ P) (hps : p ∈ S)
    (hu : fluxArrival S d k p u x) :
    fluxEnvelope S P d k x ≤ E (u x) ∧ 0 < u x ∧ ‖gapBaseGradient S u x‖ = 1 := by
  obtain ⟨δ,T,γ,V,hδ,hT,hγ,h0,he,hv,hg⟩ := hu
  have hoff : 0 < k * R S d p / 20 := by
    have := cappedRadius_pos hs hd hps
    positivity
  have hi : Icc 0 T ⊆ Ioo (-δ) (2*d) :=
    fun _ h => ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt hT.2⟩
  have h := mass_unit_distance (γ := γ) (V := V) hT.1.le (fun _ ht => hγ _ (hi ht))
  rw [h0,he] at h
  rw [hv,hg]
  refine ⟨(iInf₂_le p hp).trans ?_,add_pos hoff hT.1,
    (hγ T (hi (right_mem_Icc.mpr hT.1.le))).2.1⟩
  rw [ENNReal.ofReal_add hoff.le hT.1.le]
  exact add_le_add_right h _

theorem flux_shift_gradient {S : Set E3} {x : E3} {u : E3 → ℝ}
    (hs : embedded_surface S) (hx : x ∈ S) (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    gapBaseGradient S (fun y => c + u y) x = gapBaseGradient S u x := by
  obtain ⟨g,hg⟩ := hs x hx
  rw [higher_gradient_local hs hx hg (hu.const_add c), higher_gradient_local hs hx hg hu]
  simp only [gradient, fderiv_const_add]

end RemovableSingularityLean.IntrinsicFlux
