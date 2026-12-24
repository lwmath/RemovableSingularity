/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandFamily
public import RemovableSingularityLean.Weights.BandSegmentTransverse

/-!
# A single moving list on the actual count domain

§6. Labels are exactly the original
segment hits. Every original hit lies in the preceding domain.
All continuations are C¹ and lie on the same surface.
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p n : X → E3} {z : X} {S : Set E3} {T : ℝ}

theorem band_chart_family (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ (p : X → E3) (z : X),
      ContDiffAt ℝ 1 p z → (∀ᶠ w in 𝓝 z, p w ∈ S) → p z ∈ countDomain S M δ (i+1) →
      let T := bandLength (δ (i+1)*M)
      ∃ (n : X → E3) (s : Finset ℝ) (a : ℝ → X → ℝ), ContDiffAt ℝ 1 n z ∧
        (∀ᶠ w in 𝓝 z, gapBaseNormal S (p w) (p w) = n w ∨
          gapBaseNormal S (p w) (p w) = -n w) ∧
        0 ∈ s ∧ (∀ t, t ∈ s ↔ t ∈ bandAtoms S (p z) (n z) T) ∧
        (∀ y ∈ s, a y z = y) ∧ (∀ᶠ w in 𝓝 z, a 0 w = 0) ∧
        (∀ y ∈ s, ContDiffAt ℝ 1 (a y) z ∧
          ContDiffAt ℝ 1 (fun w => bandPoint (p w) (n w) (a y w)) z ∧
          (∀ᶠ w in 𝓝 z, bandPoint (p w) (n w) (a y w) ∈ S) ∧
          bandPoint (p z) (n z) (a y z) ∈ countDomain S M δ i) ∧
        ∀ᶠ w in 𝓝 z, ∀ t, t ∈ bandAtoms S (p w) (n w) T ↔
          t ∈ s.image (fun y => a y w) ∧ |t| ≤ T := by
  filter_upwards [band_domains hs hp h hd hstep N,band_segment_transverse hs h hd N]
    with M hdom htr
  intro i hi p z hc hmem hx T
  obtain ⟨n,he,hn,hsign⟩ := band_chart_normal hs hc hmem
  obtain ⟨h0,hf,ha⟩ := hdom i hi (p z) hx (n z) (Or.inl he)
  have hh := htr i hi (p z) hx
  dsimp only at hh
  rw [← he] at hh
  let s := bandSupport S (p z) (n z) T
  have heq : ∀ t, t ∈ s ↔ t ∈ bandAtoms S (p z) (n z) T := mem_band_support hf
  have his := (heq 0).mpr h0
  obtain ⟨a,he',hz,hc',hcov⟩ := band_family hc hn hmem hh.1 hp hh.2.1 heq his hh.2.2
  refine ⟨n,s,a,hn,hsign,his,heq,he',hz,?_,hcov⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := hc' y hy
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [he' y hy]
  exact (ha y ((heq y).mp hy)).1

end RemovableSingularityLean.Weights
