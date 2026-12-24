/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenArcs
import Mathlib.Tactic.Choose

/-!
# The exterior area formula on the individual arcs

§5. Both the fan and the interval number are
part of the arc index. All the weights use the same maps.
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

/-- The selected arclength arcs, indexed by a fan and an interval number. -/
@[expose] def FluxLevelArcs (S V P : Set E3) (d k : ℝ) (ν : E3 → E3)
    (A : E3 → Q → E3 × E3) (T : E3 → ℝ → ℝ)
    (ε : fluxContributing S P V d k → ℝ)
    (a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ)
    (b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ)
    (g : ↥(fluxContributing S P V d k) × ℕ → Q → E3) : Prop :=
  FluxLevelCharts S V P d k ν A T ε a ∧
  ∀ p, FluxOpenArcs S V P d k ν A T p (ε p) (a p)
    (fun n => b (p,n)) (fun n => c (p,n)) (fun n => L (p,n)) (fun n => g (p,n))

theorem flux_level_arcs {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : fluxContributing S P V d k → ℝ}
    {a : fluxContributing S P V d k → ℝ → ℝ ≃o ℝ}
    (hc : FluxLevelCharts S V P d k ν A T ε a) :
    ∃ b c L g, FluxLevelArcs S V P d k ν A T ε a b c L g := by
  choose b c L g hg using flux_open_arcs hs hproper ho hd hk hsel hc
  exact ⟨Function.uncurry b,Function.uncurry c,Function.uncurry L,Function.uncurry g,hc,hg⟩

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_open_sum (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {w : E3 → ℝ≥0∞} (hbuf : ∀ x ∈ S, w x ≠ 0 → closedBall x (13/4*d) ⊆ V)
    (hw : AEMeasurable w ((surfaceMeasure E3).restrict (fluxOmega S P d k))) :
    (∫⁻ x in fluxOmega S P d k, w x ∂surfaceMeasure E3) =
      E svAreaFactor * ∫⁻ r, ∑' i : ↥(fluxContributing S P V d k) × ℕ, ∫⁻ t in Ioo 0 (L i r), w (g i (r,t)) := by
  refine (ha.1.2.2.2.2.2 w hbuf hw).2.trans ?_
  congr 1
  apply lintegral_congr
  intro r
  rw [tsum_prod']
  exact tsum_congr fun p => ((ha.2 p).2 r).2.2.2 w

theorem flux_open_injective (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {i j : ↥(fluxContributing S P V d k) × ℕ} {u v : Q}
    (hu : u.2 ∈ Ioo 0 (L i u.1)) (hv : v.2 ∈ Ioo 0 (L j v.1))
    (he : g i u = g j v) : i = j ∧ u = v := by
  obtain ⟨p,n⟩ := i
  obtain ⟨q,m⟩ := j
  obtain ⟨r,x⟩ := u
  obtain ⟨s,y⟩ := v
  obtain ⟨h₁,hx,_,hr,_⟩ := (((ha.2 p).2 r).2.2.1 n).2.2 x hu
  obtain ⟨h₂,hy,_,hs,_⟩ := (((ha.2 q).2 s).2.2.1 m).2.2 y hv
  have hrs : r = s := hr.symm.trans ((congrArg (fluxRadius S P d k) he).trans hs)
  subst s
  have hpq : p = q := by
    by_contra hn
    exact disjoint_left.mp (ha.1.2.2.1 p q hn)
      ⟨(r,x + a p r (b (p,n) r)),h₁,hx.symm⟩
      ⟨(r,y + a q r (b (q,m) r)),h₂,hy.symm.trans he.symm⟩
  subst q
  let B := fun n => a p r (b (p,n) r)
  let C := fun n => a p r (c (p,n) r)
  have he' : x + B n = y + B m := by
    have hg := (ha.1.2.1 p).2.injective
    have h := @hg ⟨(r,x+B n),h₁⟩ ⟨(r,y+B m),h₂⟩ (hx.symm.trans (he.trans hy))
    exact congrArg (fun z => z.val.2) h
  have hit (k x) (h : x ∈ Ioo 0 (L (p,k) r)) : x + B k ∈ Ioo (B k) (C k) := by
    rw [show L (p,k) r = C k - B k from (((ha.2 p).2 r).2.2.1 k).1] at h
    exact ⟨lt_add_of_pos_left _ h.1,lt_sub_iff_add_lt.mp h.2⟩
  have hnm : n = m := by
    by_contra hn
    exact disjoint_left.mp (((ha.2 p).2 r).2.1 n m hn) (hit n x hu) (he'.symm ▸ hit m y hv)
  subst m
  exact ⟨rfl,Prod.ext rfl (add_right_cancel he')⟩

end RemovableSingularityLean.IntrinsicFlux
