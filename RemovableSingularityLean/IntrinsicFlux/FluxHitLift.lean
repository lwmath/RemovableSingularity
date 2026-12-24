/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxOpenSum
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Lifting the crossing weights to the surface

§5. Extend each weight by zero outside the image
of the corresponding open arc chart. Injectivity across labels
ensures that only one summand contributes at each interior point.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory
open scoped ENNReal

local notation "Q" => ℝ × ℝ

variable {S V P : Set E3} {d k : ℝ} {ν : E3 → E3}
    {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}

theorem flux_hit_lift {K : Set E3} {H : ℝ} (hsel : FluxTurnSelection S V K H d k P A T)
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    {w : ↥(fluxContributing S P V d k) × ℕ → Q → ℝ≥0∞}
    (hw : ∀ i, Measurable (w i)) :
    ∃ W : E3 → ℝ≥0∞, Measurable W ∧ ∀ i (r x : ℝ), x ∈ Ioo 0 (L i r) →
      W (g i (r,x)) = w i (r,x) := by
  have hz : (fluxContributing S P V d k).Finite := hsel.1.subset fun _ hp => hp.1
  let _ := hz.fintype
  let D := fun i => {z : Q | z.2 ∈ Ioo 0 (L i z.1)}
  let X := fun i => (D i).domRestrict (g i)
  let W := fun i => Function.extend (X i) ((D i).domRestrict (w i)) (fun _ => 0)
  have he (i) : MeasurableEmbedding (X i) := by
    obtain ⟨_,_,hL,hg⟩ := (ha.2 i.1).1 i.2
    have hm : MeasurableSet (D i) := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hL.comp measurable_fst))
    have := hm.standardBorel
    have hX : Measurable (X i) := hg.comp measurable_subtype_coe
    refine hX.measurableEmbedding fun u v huv => Subtype.ext ?_
    exact (flux_open_injective ha (i := i) (j := i) u.property v.property huv).2
  have hW (i) : Measurable (W i) :=
    (he i).measurable_extend ((hw i).comp measurable_subtype_coe) measurable_const
  refine ⟨fun y => ∑' i, W i y,Measurable.tsum hW,?_⟩
  intro i r x hx
  change (∑' j, W j (g i (r,x))) = _
  rw [tsum_eq_single i]
  · exact (he i).injective.extend_apply _ _ ⟨(r,x),hx⟩
  intro j hji
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨z,hz'⟩
  exact hji (flux_open_injective ha (i := j) (j := i) (u := z.val) (v := (r,x))
    z.property hx hz').1

end RemovableSingularityLean.IntrinsicFlux
