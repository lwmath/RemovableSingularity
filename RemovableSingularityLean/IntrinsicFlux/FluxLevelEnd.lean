/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxLevelUnit
public import RemovableSingularityLean.IntrinsicFlux.FluxLevelBranch
import Mathlib.Tactic.Linarith

/-!
# Arclength and the minimizing side at a corner

§5. The inverse length coordinate preserves signs.
At an endpoint the strict minimizing half of the polar arc has a
single incoming direction. The opposite half leaves the level.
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

/-- A unit-speed polar arc, with its minimizing side specified by the
sign of the oriented terminal derivative. -/
@[expose] def FluxLevelEnd (S : Set E3) (ν : E3 → E3) (s : E3 → ℝ)
    (r m : ℝ) (x b : E3) (g : ℝ → E3 × E3) : Prop :=
  g 0 = (x,b) ∧ Continuous g ∧
  (∀ u, (g u).1 ∈ S ∧
    HasDerivAt (fun v => (g v).1) (tubeCross (ν (g u).1) (g u).2) u ∧
    ‖tubeCross (ν (g u).1) (g u).2‖ = 1) ∧
  ∀ᶠ u in 𝓝 (0 : ℝ), (s (g u).1 = r ↔ 0 ≤ m * u) ∧
    (0 < m * u → (g u).1 ∉ fluxInterface S s ∧ fluxIncoming S s (g u).1 = {(g u).2})

theorem flux_level_end {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} {ε r θ : ℝ} (hε : ε = 1 ∨ ε = -1) (hθ : θ ∈ Ioo (-π) π) :
    let X := fun q => (A p q).1
    let l := k * cappedRadius S d p / 20
    let τ := fluxClosedStop (T p)
    let s := fluxRadius S P d k
    let t := r-l
    let z := fun u => A p (t,θ+ε*u)
    let j := fun u => fluxPolarDensity (A p) (t,θ+ε*u)
    let m := ε * deriv τ θ
    (∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      D X q (0,1) = (ε * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2 ∧
      q.1/2 ≤ fluxPolarDensity (A p) q) →
    2*l < r → l + τ θ = r → ContDiffAt ℝ 1 τ θ → deriv τ θ ≠ 0 →
    ∃ a : ℝ ≃o ℝ, a 0 = 0 ∧ (∀ t, a t = ∫ u in (0 : ℝ)..t, j u) ∧
      FluxLevelEnd S ν s r m (A p (τ θ,θ)).1 (A p (τ θ,θ)).2 (z ∘ a.symm) := by
  intro X l τ s t z j m hor hcore hr hτ hdτ
  obtain ⟨hA,_,_,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel hp
  have he : t = τ θ := by unfold t; rw [← hr,add_sub_cancel_left]
  have hi : t ∈ Ioo 0 (2*d) := he.symm ▸ (ht θ (Ioo_subset_Icc_self hθ)).2.1
  obtain ⟨a,h0,ha,_,_,hg,hc,hv⟩ :=
    flux_level_unit hs hproper ho hd hk hsel hp (ν := ν) (θ := θ) hε hi hor
  have hb := flux_level_branch hs hproper ho hd hk hsel hp hθ hε hcore hr hτ hdτ
  refine ⟨a,h0,ha,hg.trans (congrArg (fun t => A p (t,θ)) he),hc,
    fun u => ⟨(hA t hi _).1.1,hv u⟩,?_⟩
  have he0 : a.symm 0 = 0 := a.symm_apply_eq.mpr h0.symm
  have hlim : Tendsto a.symm (𝓝 0) (𝓝 0) := by
    simpa only [he0] using (a.symm.continuous.tendsto 0)
  filter_upwards [hlim.eventually hb] with u hu
  have hpos : 0 < a.symm u ↔ 0 < u := by
    simpa only [he0] using (a.symm.lt_iff_lt (x := 0) (y := u))
  have hneg : a.symm u < 0 ↔ u < 0 := by
    simpa only [he0] using (a.symm.lt_iff_lt (x := u) (y := 0))
  have hp : 0 < m * a.symm u ↔ 0 < m * u := by simp only [mul_pos_iff,hpos,hneg]
  have hn : 0 ≤ m * a.symm u ↔ 0 ≤ m * u := by
    simp only [← not_lt,mul_neg_iff,hpos,hneg]
  exact ⟨hu.1.trans hn,fun h => hu.2 (hp.mpr h)⟩

end RemovableSingularityLean.IntrinsicFlux
