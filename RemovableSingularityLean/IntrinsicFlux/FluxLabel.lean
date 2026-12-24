/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxFan
import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily

/-!
# Uniqueness of a branch label in one fan

§5. Compare the terminal states at a common time, using
a half-open interval for the initial angles. No minimizing assumption
is needed for this comparison.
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

theorem flux_label {S U : Set E3} {p a b : E3} {d δ : ℝ} {A : Q → E3 × E3} {q w : Q}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ θ, A (0,θ) = (p,rayDirection a b θ))
    (hi : InjOn (rayDirection a b) (Ioc (-π) π))
    (hq : q.2 ∈ Ioc (-π) π) (hw : w.2 ∈ Ioc (-π) π)
    (ht : q.1 ∈ Ioo 0 (2*d)) (he : q.1 = w.1) (hend : A q = A w) : q = w := by
  have ht' : q.1 ∈ Ioo (-δ) (2*d) := ⟨(neg_lt_zero.mpr hδ).trans ht.1,ht.2⟩
  have ht0 : (0 : ℝ) ∈ Ioo (-δ) (2*d) := ⟨neg_lt_zero.mpr hδ,ht.1.trans ht.2⟩
  have hh : A (q.1,q.2) = A (q.1,w.2) := hend.trans (by rw [he])
  have hv := (mass_unit_unique hs hp ho isOpen_Ioo isPreconnected_Ioo
    (fun s h => (hA s h q.2).1) (fun s h => (hA s h w.2).1) ht'
    (congrArg Prod.fst hh) (congrArg Prod.snd hh) 0 ht0).2
  simp only [h0] at hv
  exact Prod.ext he (hi hq hw hv)

end RemovableSingularityLean.IntrinsicFlux
