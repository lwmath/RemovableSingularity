/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxAngularRate
import Mathlib.Tactic.FieldSimp

/-!
# A continuous formula for the polar defect

§5. On the strict interior the divergence error equals
an expression in the first derivatives of the flow. This expression
extends to the last time without selecting a trace on the interface.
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

@[expose] noncomputable def fluxPolarError (A : Q → E3 × E3) (l : ℝ) (q : Q) : ℝ :=
  let W := massAngular A q
  ⟪W.2,W.1⟫ / ‖W.1‖^2 - 1 / (l + q.1)

theorem flux_polar_error {S U : Set E3} {s : E3 → ℝ} {A : Q → E3 × E3}
    {d δ t θ l m : ℝ} {j : ℝ → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (ht : t ∈ Ioo 0 (2*d))
    (hj : HasDerivAt j m t) (hpos : 0 < j t)
    (hgram : ∀ r ∈ Ioo 0 (2*d), let L := fderiv ℝ (fun y => (A y).1) (r,θ)
      ⟪L (0,1), L (0,1)⟫ = j r ^ 2)
    (hr : s (A (t,θ)).1 = l + t)
    (hd : fluxHasDiv S (fluxDirection S s) (A (t,θ)).1 (m / j t)) :
    fluxError S s (A (t,θ)).1 = fluxPolarError A l (t,θ) := by
  have hi (r) (h : r ∈ Ioo 0 (2*d)) : r ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans h.1,h.2⟩
  have hw (r) (h : r ∈ Ioo 0 (2*d)) :
      ⟪(massAngular A (r,θ)).1,(massAngular A (r,θ)).1⟫ = j r ^ 2 := by
    have hf := ((hA r (hi r h) θ).2.differentiableAt one_ne_zero).hasFDerivAt
    have h' := hgram r h
    dsimp only at h'
    rw [show fderiv ℝ (fun y => (A y).1) (r,θ) = _ from hf.fst.fderiv] at h'
    exact h'
  have ha := flux_angular_rate hA isOpen_Ioo hs hp ho (hi t ht) θ hj
    ((isOpen_Ioo.eventually_mem ht).mono hw)
  simp only [fluxError,hd.eq,hr,fluxPolarError,ha,← real_inner_self_eq_norm_sq,hw t ht]
  field_simp

end RemovableSingularityLean.IntrinsicFlux
