/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcUnique
public import RemovableSingularityLean.IntrinsicFlux.FluxArcClassify
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Matching the actual ends at each regular level

§5. At any level the relation uses equality of the
actual endpoint positions. For almost every level each positive
arc has at most one successor and at most one predecessor.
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

/-- Match a terminal position with an initial position on the same level. -/
@[expose] def FluxArcNext {ι : Type} (L : ι → ℝ → ℝ) (g : ι → Q → E3)
    (r : ℝ) (i j : ι) : Prop :=
  0 < L i r ∧ 0 < L j r ∧ g i (r,L i r) = g j (r,0)

theorem flux_arc_matching {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let R := FluxArcNext L g
    (∀ i j, MeasurableSet {r | R r i j}) ∧
    ∀ᵐ r : ℝ, let M := {i : ↥Z × ℕ | 0 < L i r}
      InjOn (fun i => g i (r,0)) M ∧ InjOn (fun i => g i (r,L i r)) M ∧
      (∀ i j k, R r i j → R r i k → j = k) ∧ (∀ i j k, R r i k → R r j k → i = j) := by
  intro Z R
  constructor
  · intro i j
    have hi := ((ha.2 i.1).1 i.2).2.2
    have hj := ((ha.2 j.1).1 j.2).2.2
    exact (measurableSet_lt measurable_const hi.1).inter
      ((measurableSet_lt measurable_const hj.1).inter (measurableSet_eq_fun
        (hi.2.comp (measurable_id.prodMk hi.1))
        (hj.2.comp (measurable_id.prodMk measurable_const))))
  have hu := flux_arc_unique hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  filter_upwards [flux_arc_classify hs hproper ho hd hk hsel ha] with r hr
  intro M
  have hdj (p : Z) (n m : ℕ) (hn : (p,n) ∈ M) (hm : (p,m) ∈ M)
      (he : b (p,n) r = b (p,m) r ∨ c (p,n) r = c (p,m) r) : n = m := by
    have hlt (i : ℕ) (h : (p,i) ∈ M) : a p r (b (p,i) r) < a p r (c (p,i) r) :=
      sub_pos.mp (lt_of_lt_of_eq (show 0 < L (p,i) r from h) (((ha.2 p).2 r).2.2.1 i).1)
    by_contra hne
    have hf := Ioo_disjoint_Ioo.mp (((ha.2 p).2 r).2.1 n m hne)
    have h₁ := hlt n hn
    have h₂ := hlt m hm
    dsimp only at hf
    rcases he with he|he
    · rw [he,max_self] at hf
      rw [he] at h₁
      exact not_lt.mpr hf (lt_min h₁ h₂)
    rw [he,min_self] at hf
    rw [he] at h₁
    exact not_lt.mpr hf (max_lt h₁ h₂)
  have h₁ : InjOn (fun i => g i (r,0)) M := by
    rintro ⟨p,n⟩ hn ⟨q,m⟩ hm he
    have hj := (hr (q,m) hm).1
    change g (p,n) (r,0) = g (q,m) (r,0) at he
    rw [← he] at hj
    obtain ⟨hpq,h⟩ := hu p q r true _ _ _ (hr (p,n) hn).1 hj
    subst q
    exact Prod.ext rfl (hdj p n m hn hm (Or.inl h))
  have h₂ : InjOn (fun i => g i (r,L i r)) M := by
    rintro ⟨p,n⟩ hn ⟨q,m⟩ hm he
    have hj := (hr (q,m) hm).2
    change g (p,n) (r,L (p,n) r) = g (q,m) (r,L (q,m) r) at he
    rw [← he] at hj
    obtain ⟨hpq,h⟩ := hu p q r false _ _ _ (hr (p,n) hn).2 hj
    subst q
    exact Prod.ext rfl (hdj p n m hn hm (Or.inr h))
  exact ⟨h₁,h₂,fun _ _ _ h h' => h₁ h.2.1 h'.2.1 (h.2.2.symm.trans h'.2.2),
    fun _ _ _ h h' => h₂ h.1 h'.1 (h.2.2.trans h'.2.2.symm)⟩

end RemovableSingularityLean.IntrinsicFlux
