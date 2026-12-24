/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWeightedRay
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialDensity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-!
# The four terms of the weighted radial flux

§5. Use the actual positive area
factor on the ray. The angular derivative of the normal cancels
between the turning term and the radial correction.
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
local notation "D" => fderiv ℝ

open scoped NNReal

/-- The test derivative term in parameter measure. -/
@[expose] noncomputable def fluxTestDensity (A : Q → E3 × E3)
    (a : Q → ℝ) (f : E3 → ℝ) (l : ℝ) (q : Q) : ℝ :=
  2 * f (A q).1 * a q / (l + q.1) * deriv (fun t => f (A (t,q.2)).1) q.1 * fluxPolarDensity A q

/-- The contribution of the Jacobi defect. -/
@[expose] noncomputable def fluxDefectDensity (A : Q → E3 × E3)
    (a : Q → ℝ) (f : E3 → ℝ) (l : ℝ) (q : Q) : ℝ :=
  f (A q).1 ^ 2 * a q / (l + q.1) * fluxPolarError A l q * fluxPolarDensity A q

/-- The signed normal derivative term along angular levels. -/
@[expose] noncomputable def fluxTurningDensity (A : Q → E3 × E3)
    (ν : E3 → E3) (β : E3 × E3 → Cov) (f : E3 → ℝ) (l ε : ℝ) (q : Q) : ℝ :=
  let X := fun z => (A z).1
  let N := ν ∘ X
  f (X q)^2 * (ε * β (X q,N q) (D N q (0,1))) / (l + q.1)

/-- The weighted flux across an endpoint of a radial interval. -/
@[expose] noncomputable def fluxRayEnd (A : Q → E3 × E3)
    (a : Q → ℝ) (f : E3 → ℝ) (l : ℝ) (q : Q) : ℝ :=
  f (A q).1 ^ 2 * (a q * fluxPolarDensity A q / (l + q.1))

theorem flux_ray_identity {F : E3 → E3 → ℝ} {S : Set E3} {A : Q → E3 × E3}
    {f : E3 → ℝ} {l T θ : ℝ} {L : ℝ≥0} (hl : 0 < l) (ht : l ≤ T)
    (hf : LipschitzOnWith L (fun t => f (A (t,θ)).1) (Icc l T))
    (ν : E3 → E3) (β : E3 × E3 → Cov) (ε : ℝ) :
    let a := fun q => fluxRadialA F S (A q).1 (A q).2
    let j := fun r => fluxPolarDensity A (r,θ)
    let v := fun q => fluxTestDensity A a f l q + fluxDefectDensity A a f l q +
      fluxTurningDensity A ν β f l ε q + fluxRadialDensity F S A ν β f l ε q
    (∀ t ∈ Icc l T, ContDiffAt ℝ 1 a (t,θ)) →
    (∀ t ∈ Icc l T, ContDiffAt ℝ 1 j t ∧ 0 < j t ∧
      fluxPolarError A l (t,θ) = deriv j t / j t - 1 / (l+t)) →
    (∫ t in l..T, v (t,θ)) = fluxRayEnd A a f l (T,θ) - fluxRayEnd A a f l (l,θ) := by
  intro a j v ha hj
  let b := fun t => a (t,θ)
  have hb (t) (h : t ∈ Icc l T) : ContDiffAt ℝ 1 b t :=
    (ha t h).comp t (f := fun u => (u,θ)) (contDiffAt_id.prodMk contDiffAt_const)
  have he := (flux_weighted_ray (j := j) hl ht hf hb
    (fun t h => ⟨(hj t h).1,(hj t h).2.1⟩)).2
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  have hline : HasDerivAt (fun u : ℝ => (u,θ)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t θ)
  have hd : deriv b t = D a (t,θ) (1,0) :=
    ((ha t h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (f := fun u : ℝ => (u,θ)) hline |>.deriv
  unfold v fluxTestDensity fluxDefectDensity fluxTurningDensity fluxRadialDensity
  dsimp only [Function.comp_apply]
  rw [(hj t h).2.2,hd]
  unfold b a j
  ring

end RemovableSingularityLean.IntrinsicFlux
