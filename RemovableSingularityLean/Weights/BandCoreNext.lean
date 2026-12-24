/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCore
public import RemovableSingularityLean.Weights.BandRaise
import Mathlib.Tactic.Linarith

/-!
# Each new defining domain is inside the preceding core

§6. The central label already lies beyond
twice the preceding threshold after the first step. Thus the
preceding integrable weight restricts to the new core.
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

open InnerProductSpace OrderedLine MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}

theorem band_core_next (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      countDomain S M δ (i+1) ⊆ countCore S M δ i := by
  filter_upwards [band_domains hs hp h hd hstep N] with M hm
  intro i hi x hx
  obtain ⟨h0,_,hh⟩ := hm i hi x hx _ (Or.inl rfl)
  have he := hh 0 h0
  simp only [bandPoint,zero_mul,zero_smul,add_zero] at he
  refine ⟨he.1.1,or_iff_not_imp_left.mpr fun hne => ?_⟩
  have hh' : 0 < bandCutoff (δ i*M) := Real.exp_pos _
  linarith only [hh',he.2 hne]

theorem band_core_continuous (hs : embedded_surface S)
    (hreg : bandRegular E3 S (countDomain S M δ i) W) :
    ContinuousOn W (countCore S M δ i) := by
  intro x hx
  exact (band_regular_within hs hx.1.1 hx.1.2.1 hreg
    (count_core_subset S M δ i hx)).continuousWithinAt.mono (fun _ hz => hz.1.1)

end RemovableSingularityLean.Weights
