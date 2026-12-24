/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnContinuous
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Speed of a positively oriented polar arc

§5. At fixed radial time the angular parameter ranges
over the real line. Reversing the angle when required by the fan
orientation makes the coefficient of the quarter turn positive.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped Real ContDiff

local notation "Q" => ℝ × ℝ
local notation "D" => fderiv ℝ

theorem flux_level_speed {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} {ε t θ : ℝ} (hε : ε = 1 ∨ ε = -1) (ht : t ∈ Ioo 0 (2*d)) :
    let X := fun q => (A p q).1
    let z := fun u => A p (t,θ+ε*u)
    let j := fun u => fluxPolarDensity (A p) (t,θ+ε*u)
    (∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      D X q (0,1) = (ε * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2 ∧
      q.1/2 ≤ fluxPolarDensity (A p) q) →
    Continuous j ∧ ∀ u, t/2 ≤ j u ∧
      HasDerivAt (fun v => (z v).1) (j u • tubeCross (ν (z u).1) (z u).2) u := by
  intro X z j hor
  let q := fun u => (t,θ+ε*u)
  have hA := (flux_turn_continuous hs hproper ho hd hk hsel hp).1
  have hc (u) : ContDiffAt ℝ 1 X (q u) := (hA t ht _).2.fst
  have hq (u) : HasDerivAt q (ε • ((0,1) : Q)) u := by
    have h := (hasDerivAt_const u t).prodMk (((hasDerivAt_id' u).const_mul ε).const_add θ)
    simpa [q] using h
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro u
    have hj : ContinuousAt (fluxPolarDensity (A p)) (q u) :=
      (((hc u).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).norm
    exact hj.comp (f := q) (hq u).continuousAt
  intro u
  obtain ⟨hrot,hj⟩ := hor (q u) ht
  refine ⟨hj,?_⟩
  have hy := ((hc u).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u (hq u)
  have he : ε * ε = 1 := by rcases hε with rfl | rfl <;> simp
  rw [map_smul,hrot,smul_smul,← mul_assoc,he,one_mul] at hy
  exact hy

end RemovableSingularityLean.IntrinsicFlux
