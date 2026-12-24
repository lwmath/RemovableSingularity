/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandImplicit
public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local uniqueness preserves equality and order along a path
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

/-- A signed continuation, with the size bound needed for transversality. -/
@[expose] def bandContinuation (S : Set E3) (X : ℝ → E3) (n : E3 → E3) (T : ℝ)
    (a : E3 → ℝ) : Prop :=
  ∀ t ∈ I, ContDiffAt ℝ 1 a (X t) ∧ (∀ᶠ z in 𝓝[S] (X t), bandPoint z (n z) (a z) ∈ S) ∧
    |a (X t)| ≤ T

@[expose] def bandCrosses (S : Set E3) (n : E3 → E3) (T : ℝ) (x : E3) : Prop :=
  ∀ r ∈ bandAtoms S x (n x) T, ∃ f, defines_surface_at 2 f S (bandPoint x (n x) r) ∧
    fderiv ℝ f (bandPoint x (n x) r) (n x) ≠ 0

theorem band_path_order (hX : MapsTo X I S) (hd : ContinuousOn X I)
    (hr : ∀ t ∈ I, 0 < ‖X t‖) (hn : ∀ t ∈ I, ContDiffAt ℝ 1 n (X t))
    (htr : ∀ t ∈ I, bandCrosses S n T (X t))
    {a b : E3 → ℝ} (ha : bandContinuation S X n T a) (hb : bandContinuation S X n T b)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h : a (X t₀) < b (X t₀)) : ∀ t ∈ I, a (X t) < b (X t) := by
  let A := fun t : I => a (X t)
  let B := fun t : I => b (X t)
  have hc : Continuous (fun t : I => X t) := continuousOn_iff_continuous_domRestrict.mp hd
  have ha' : Continuous A := continuous_iff_continuousAt.mpr fun t =>
    (ha t t.property).1.continuousAt.comp (f := fun u : I => X u) (x := t) hc.continuousAt
  have hb' : Continuous B := continuous_iff_continuousAt.mpr fun t =>
    (hb t t.property).1.continuousAt.comp (f := fun u : I => X u) (x := t) hc.continuousAt
  let U := {t : I | A t < B t}
  have hopen : IsOpen U := isOpen_lt ha' hb'
  have hclosed : IsClosed U := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
    intro t ht
    have hle : B t ≤ A t := le_of_not_gt ht
    rcases hle.eq_or_lt with he|hlt
    · have hma (u : I) := (ha u u.property).2.1.self_of_nhdsWithin (hX u.property)
      have hmb (u : I) := (hb u u.property).2.1.self_of_nhdsWithin (hX u.property)
      obtain ⟨f,hf,hf'⟩ := htr t t.property (A t) ⟨(ha t t.property).2.2,hma t⟩
      obtain ⟨g,_,_,_,hu⟩ := band_implicit (p := id) contDiffAt_id (hn t t.property)
        (hr t t.property) (hma t) hf hf'
      have ht₁ : Tendsto (fun u : I => (X u,A u)) (𝓝 t) (𝓝 (X t,A t)) :=
        (hc.prodMk ha').continuousAt
      have ht₂ : Tendsto (fun u : I => (X u,B u)) (𝓝 t) (𝓝 (X t,A t)) := by
        rw [← he]; exact (hc.prodMk hb').continuousAt
      filter_upwards [ht₁.eventually hu,ht₂.eventually hu] with u hu₁ hu₂
      exact ((hu₁ (hma u)).trans (hu₂ (hmb u)).symm).not_lt
    filter_upwards [(isOpen_lt hb' ha').mem_nhds hlt] with u hu
    exact (show B u < A u from hu).not_gt
  let _ : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  have hall := IsClopen.eq_univ (s := U) ⟨hclosed,hopen⟩
    ⟨⟨t₀,ht₀⟩,h⟩
  intro t ht
  exact show (⟨t,ht⟩ : I) ∈ U from hall.symm ▸ mem_univ _


end RemovableSingularityLean.Weights
