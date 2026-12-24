/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelSpeed
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelLength
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Unit speed on an oriented polar slice

§5. Invert the angular length integral at fixed
positive time. This parametrizes the entire polar slice, with no
claim that every point on it remains minimizing.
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

theorem flux_level_unit {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    ∃ a : ℝ ≃o ℝ, a 0 = 0 ∧ (∀ t, a t = ∫ u in (0 : ℝ)..t, j u) ∧
      (∀ u, HasDerivAt a (j u) u) ∧
      (∀ u, HasDerivAt a.symm (j (a.symm u))⁻¹ u) ∧
      let g := fun u => z (a.symm u)
      g 0 = A p (t,θ) ∧ Continuous g ∧
      ∀ u, HasDerivAt (fun v => (g v).1) (tubeCross (ν (g u).1) (g u).2) u ∧
        ‖tubeCross (ν (g u).1) (g u).2‖ = 1 := by
  intro X z j hor
  obtain ⟨hc,hj⟩ := flux_level_speed hs hproper ho hd hk hsel hp (ν := ν) (θ := θ) hε ht hor
  obtain ⟨a,h0,ha,ha',hi,_⟩ := flux_level_length (half_pos ht.1) hc (fun u => (hj u).1)
  refine ⟨a,h0,ha,ha',hi,?_⟩
  intro g
  have he : a.symm 0 = 0 := a.symm_apply_eq.mpr h0.symm
  have hA := (flux_turn_continuous hs hproper ho hd hk hsel hp).1
  refine ⟨by simp [g,z,he],?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro u
    have hq : ContinuousAt (fun v => (t,θ + ε*a.symm v)) u :=
      continuousAt_const.prodMk (continuousAt_const.add (continuousAt_const.mul
        a.symm.continuous.continuousAt))
    exact (hA t ht _).2.continuousAt.comp (f := fun v => (t,θ + ε*a.symm v)) hq
  intro u
  let v := a.symm u
  have hpj : 0 < j v := (half_pos ht.1).trans_le (hj v).1
  constructor
  · have hh := (hj v).2.scomp u (hi u)
    change HasDerivAt (fun t => (g t).1)
      ((j v)⁻¹ • j v • tubeCross (ν (g u).1) (g u).2) u at hh
    rwa [inv_smul_smul₀ hpj.ne'] at hh
  have h := (hor (t,θ+ε*v) ht).1
  have hnorm := congrArg norm h
  change j v = ‖(ε * j v) • tubeCross (ν (g u).1) (g u).2‖ at hnorm
  have hε' : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  rw [norm_smul,norm_mul,hε',one_mul,Real.norm_eq_abs,abs_of_pos hpj] at hnorm
  exact mul_left_cancel₀ hpj.ne' (hnorm.symm.trans (mul_one _).symm)

end RemovableSingularityLean.IntrinsicFlux
