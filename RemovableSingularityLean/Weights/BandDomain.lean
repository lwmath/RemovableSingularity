/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCount
import Mathlib.Tactic.Linarith

/-!
# Domains of the successive counts

§6. The base weight needs no curvature cutoff.
All later steps read values strictly above twice the preceding cutoff.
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


@[expose] noncomputable def countDomain (S : Set E3) (M : ℝ) (δ : ℕ → ℝ)
    (i : ℕ) : Set E3 :=
  {x ∈ S ∩ countBand M i | i = 0 ∨ bandCutoff (δ i*M) / 10 < relativeCurvatureRadius S x}

theorem band_domains {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ n : E3, n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x →
      let A := bandAtoms S x n (bandLength (δ (i+1)*M))
      0 ∈ A ∧ A.Finite ∧
      ∀ t ∈ A, bandPoint x n t ∈ countDomain S M δ i ∧
        (i ≠ 0 → 2 * bandCutoff (δ i*M) < relativeCurvatureRadius S (bandPoint x n t)) := by
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  have hprev : ∀ᶠ M : ℝ in atTop, i ≠ 0 →
      2 * bandCutoff (δ i*M) ≤ bandCutoff (δ (i+1)*M) / 20 := by
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ hne => (hne hi).elim
    filter_upwards [band_previous_cutoff (hd i) (hd (i+1)) (hstep i (by omega))] with M hm
    exact fun _ => hm
  filter_upwards [band_count hs hp h (hd (i+1)),hprev] with M hm hm'
  intro x hx n hn A
  obtain ⟨h0,hf,ha⟩ := hm i x hx.1 (hx.2.resolve_left (by omega)) n hn
  refine ⟨h0,hf,?_⟩
  intro t ht
  obtain ⟨hy,hr⟩ := ha t ht
  refine ⟨⟨hy,?_⟩,fun hi => lt_of_le_of_lt (hm' hi) hr⟩
  by_cases hi : i = 0
  · exact Or.inl hi
  have hl : 0 < bandCutoff (δ i*M) := Real.exp_pos _
  exact Or.inr (by linarith only [hm' hi,hr,hl])

end RemovableSingularityLean.Weights
