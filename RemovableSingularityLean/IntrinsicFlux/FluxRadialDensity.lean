/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxParameterWedge
public import RemovableSingularityLean.IntrinsicFlux.FluxSignedDensity
public import RemovableSingularityLean.IntrinsicFlux.FluxCellMeasure
import Mathlib.Tactic.Ring

/-!
# Separating the radial term from the signed polar density

§5. Multiplication by the angular speed leaves a common
orientation sign in front of the parameter wedge and the angular
normal derivative.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open scoped RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Radial contribution to the weighted polar integral in parameter measure. -/
@[expose] noncomputable def fluxRadialDensity (F : E3 → E3 → ℝ) (S : Set E3)
    (A : Q → E3 × E3) (ν : E3 → E3) (β : E3 × E3 → Cov) (f : E3 → ℝ) (l ε : ℝ) (q : Q) : ℝ :=
  let X := fun z => (A z).1
  let N := ν ∘ X
  let a := fun z => fluxRadialA F S (X z) (A z).2
  f (X q)^2 * (D a q (1,0) * fluxPolarDensity A q - ε * β (X q,N q) (D N q (0,1))) / (l + q.1)

theorem flux_radial_density {F : E3 → E3 → ℝ} {S : Set E3} {A : Q → E3 × E3} {ν : E3 → E3}
    (B : Data → Cov) (β : E3 × E3 → Cov) (f : E3 → ℝ) (l : ℝ) {ε : ℝ} {q : Q}
    (hε : ε = 1 ∨ ε = -1) (hj : 0 < fluxPolarDensity A q)
    (hJ : ⟪D (fun z => (A z).1) q (0,1),fluxOrientedFrame (ν (A q).1) (A q).2 1⟫ =
      ε * fluxPolarDensity A q) :
    let X := fun z => (A z).1
    let N := ν ∘ X
    let e := fun z => fluxOrientedFrame (N z) (A z).2
    let H := fun z => B ((X z,N z),e z)
    fluxRadialDensity F S A ν β f l ε q = fluxSignedDensity F S A ν B β f l q *
      fluxPolarDensity A q - ε * (f (X q)^2 * fluxParameterWedge H N q) := by
  intro X N e H
  let j := fluxPolarDensity A q
  have hdiv (u : ℝ) : u / (ε * j) * j = ε * u := by
    rcases hε with h | h
    · rw [h, one_mul, div_mul_cancel₀ _ hj.ne', one_mul]
    rw [h, neg_one_mul, div_neg, neg_mul, div_mul_cancel₀ _ hj.ne', neg_one_mul]
  have he (w r a b s : ℝ) : w * (a * j - ε * b) / s =
      w * (r / (ε * j) + (a - b / (ε * j)) / s) * j - ε * (w * r) := by
    rw [mul_assoc w, add_mul, hdiv, div_mul_eq_mul_div, sub_mul, hdiv]
    ring
  let a := fun z => fluxRadialA F S (X z) (A z).2
  have hJ' : ⟪D X q (0,1),e q 1⟫ = ε * j := hJ
  unfold fluxSignedDensity
  dsimp only
  rw [hJ']
  exact he (f (X q)^2) (fluxParameterWedge H N q) (D a q (1,0))
    (β (X q,N q) (D N q (0,1))) (l + q.1)

end RemovableSingularityLean.IntrinsicFlux
