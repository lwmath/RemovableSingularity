/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMass
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Finite

/-!
# Exhaustion by continuations of the original segment hits

§6. A new hit cannot appear away from the original list.
Use properness at the base segment and compactness in the
height variable. A continuation past an endpoint is kept
in the list and tested against the cutoff at its new height.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {X : Type*} [TopologicalSpace X]
  {p n : X → E3} {z : X} {S : Set E3} {T : ℝ}

theorem band_cover (hp : ContinuousAt p z) (hn : ContinuousAt n z)
    (hprop : proper_in S P₀) (hseg : ∀ t : ℝ, |t| ≤ T → bandPoint (p z) (n z) t ∈ P₀)
    {s : Finset ℝ} (hs : ∀ t, t ∈ s ↔ t ∈ bandAtoms S (p z) (n z) T)
    {a : ℝ → X → ℝ}
    (hmem : ∀ y ∈ s, ∀ᶠ w in 𝓝 z, bandPoint (p w) (n w) (a y w) ∈ S)
    (hu : ∀ y ∈ s, ∀ᶠ q : X × ℝ in 𝓝 (z,y),
      bandPoint (p q.1) (n q.1) q.2 ∈ S → q.2 = a y q.1) :
    ∀ᶠ w in 𝓝 z, ∀ t, t ∈ bandAtoms S (p w) (n w) T ↔
      t ∈ s.image (fun y => a y w) ∧ |t| ≤ T := by
  have hh : ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc (-T) T,
      bandPoint (p w) (n w) t ∈ S → t ∈ s.image (fun y => a y w) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht
    by_cases h : bandPoint (p z) (n z) t ∈ S
    · have hts := (hs t).mpr ⟨abs_le.mpr ht,h⟩
      filter_upwards [hu t hts] with q hq hq'
      exact Finset.mem_image.mpr ⟨t,hts,(hq hq').symm⟩
    have hcl : bandPoint (p z) (n z) t ∉ closure S :=
      fun h' => h (hprop.2 ⟨h',hseg _ (abs_le.mpr ht)⟩)
    have hc : ContinuousAt (fun q : X × ℝ => bandPoint (p q.1) (n q.1) q.2) (z,t) := by
      have hp' : ContinuousAt (fun q : X × ℝ => p q.1) (z,t) :=
        hp.comp (f := Prod.fst) (x := (z,t)) continuousAt_fst
      exact hp'.add ((continuousAt_snd.mul hp'.norm).smul (hn.comp (f := Prod.fst) (x := (z,t)) continuousAt_fst))
    filter_upwards [hc.eventually (isClosed_closure.isOpen_compl.mem_nhds hcl)] with q hq hq'
    exact (hq (subset_closure hq')).elim
  filter_upwards [hh,(Finset.eventually_all _).mpr hmem] with w hw hw' t
  refine ⟨fun h => ⟨hw t (abs_le.mp h.1) h.2,h.1⟩,fun h => ⟨h.2,?_⟩⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h.1
  exact hw' y hy

end RemovableSingularityLean.Weights
