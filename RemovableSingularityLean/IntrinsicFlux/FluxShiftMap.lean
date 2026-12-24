/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxShiftUnique
public import RemovableSingularityLean.IntrinsicFlux.FluxShiftRelMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable forward and backward translations

§5. Project the Borel graph onto either time and
position pair. On its domain the resulting measurable function
has the specified graph. Its value elsewhere is zero.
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

/-- Available time and position pairs for an oriented displacement. -/
@[expose] def fluxShiftDomain (F : ℝ → E3 → E3 → Prop) : Set (ℝ × E3) :=
  {z | ∃ y, F z.1 z.2 y}

/-- Translation on the stated domain, extended by zero off the domain. -/
@[expose] noncomputable def fluxShiftPoint (F : ℝ → E3 → E3 → Prop) (z : ℝ × E3) : E3 := by
  classical
  exact if h : ∃ y, F z.1 z.2 y then h.choose else 0

/-- The domain is part of the description since zero can also be a valid position. -/
@[expose] def FluxShiftMap (F : ℝ → E3 → E3 → Prop) : Prop :=
  MeasurableSet (fluxShiftDomain F) ∧ Measurable (fluxShiftPoint F) ∧
  (∀ t x y, F t x y ↔ (t,x) ∈ fluxShiftDomain F ∧ fluxShiftPoint F (t,x) = y) ∧
  ∀ z ∉ fluxShiftDomain F, fluxShiftPoint F z = 0

private theorem flux_shift_graph {F : ℝ → E3 → E3 → Prop}
    (hm : MeasurableSet {z : ℝ × E3 × E3 | F z.1 z.2.1 z.2.2})
    (hu : ∀ t x y z, F t x y → F t x z → y = z) : FluxShiftMap F := by
  let G := {z : ℝ × E3 × E3 | F z.1 z.2.1 z.2.2}
  let P := fun z : ℝ × E3 × E3 => (z.1,z.2.1)
  have hp : Measurable P := measurable_fst.prodMk measurable_snd.fst
  have hi : InjOn P G := by
    rintro ⟨t,x,y⟩ hy ⟨s,u,v⟩ hv hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    exact Prod.ext rfl (Prod.ext rfl (hu _ _ _ _ hy hv))
  have hd : MeasurableSet (fluxShiftDomain F) := by
    have he : fluxShiftDomain F = P '' G := by
      ext z
      constructor
      · rintro ⟨y,h⟩
        exact ⟨(z.1,z.2,y),h,rfl⟩
      rintro ⟨w,hw,rfl⟩
      exact ⟨_,hw⟩
    rw [he]
    exact hm.image_of_measurable_injOn hp hi
  have hf (z) (hz : z ∈ fluxShiftDomain F) : F z.1 z.2 (fluxShiftPoint F z) := by
    change ∃ y, F z.1 z.2 y at hz
    unfold fluxShiftPoint
    rw [dite_eq_left hz]
    exact hz.choose_spec
  have hz (z) (h : z ∉ fluxShiftDomain F) : fluxShiftPoint F z = 0 := by
    unfold fluxShiftPoint
    exact dite_eq_right h
  have he (t x y) : F t x y ↔ (t,x) ∈ fluxShiftDomain F ∧ fluxShiftPoint F (t,x) = y := by
    constructor
    · intro h
      exact ⟨⟨y,h⟩,hu t x _ y (hf (t,x) ⟨y,h⟩) h⟩
    rintro ⟨h,rfl⟩
    exact hf _ h
  refine ⟨hd,?_,he,hz⟩
  intro W hW
  have h : fluxShiftPoint F ⁻¹' W = P '' (G ∩ (fun z : ℝ × E3 × E3 => z.2.2) ⁻¹' W) ∪
      ((fluxShiftDomain F)ᶜ ∩ (fun _ => (0 : E3)) ⁻¹' W) := by
    ext z
    constructor
    · intro h
      by_cases hD : z ∈ fluxShiftDomain F
      · exact Or.inl ⟨(z.1,z.2,fluxShiftPoint F z),⟨hf z hD,h⟩,rfl⟩
      exact Or.inr ⟨hD,(hz z hD) ▸ (show fluxShiftPoint F z ∈ W from h)⟩
    rintro (⟨⟨t,x,y⟩,⟨hy,hW'⟩,rfl⟩|⟨hn,hW'⟩)
    · change fluxShiftPoint F (t,x) ∈ W
      rw [((he t x y).mp hy).2]
      exact hW'
    rw [mem_preimage,hz _ hn]
    exact hW'
  rw [h]
  exact ((hm.inter (hW.preimage measurable_snd.snd)).image_of_measurable_injOn hp
    (hi.mono inter_subset_left)).union (hd.compl.inter (hW.preimage measurable_const))

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_shift_maps {K : Set E3} {H : ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {B : Set ℝ} (hb : FluxShiftLevels L g B) :
    let F := FluxShiftRel L g B
    FluxShiftMap F ∧ FluxShiftMap (fun t x y => F t y x) := by
  intro F
  have hm := flux_shift_rel_measurable hsel ha hb.1
  have hu := flux_shift_unique ha hb
  refine ⟨flux_shift_graph hm (fun t => (hu t).1),flux_shift_graph ?_ ?_⟩
  · exact hm.preimage (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  exact fun t x y z => (hu t).2 y z x

end RemovableSingularityLean.IntrinsicFlux
