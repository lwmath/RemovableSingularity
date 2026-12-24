/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandTerminalZero
public import RemovableSingularityLean.Weights.BandFrame
import Mathlib.Tactic.Ring

/-!
# The exceptional set uses the unoriented central segment

§6. The count at bias one half and relative length
T/4 includes exactly the labels of physical height at most Tr/8.
Both endpoints are included.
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

@[expose] noncomputable def bandExceptional (S : Set E3) (W : E3 → ℝ)
    (θ L J : ℝ) : Set E3 :=
  {x | bandSigma S W x (gapBaseNormal S x x) (bandLength L) (1/2) (bandLength L/4) ≤
    exp (-L + 2 * J + θ * (1/20) * L)}

theorem band_middle_mass (hf : bandFrame S M δ i x p n s a)
    (W : E3 → ℝ) :
    let T := bandLength (δ (i+1)*M)
    bandSigma S W x (gapBaseNormal S x x) T (1/2) (T/4) =
      ∑ y ∈ s with |a y x| ≤ T/8, bandMass W (p x) (n x) (a y x) := by
  intro T
  obtain ⟨hpx,_,_,_,_,_,hsign,_,hs,ha,_⟩ := hf
  have hn := hsign.self_of_nhds
  rw [hpx] at hn hs ⊢
  have hfin : (bandAtoms S x (n x) T).Finite :=
    s.finite_toSet.subset fun z hz => (hs z).mpr hz
  have heq : bandSupport S x (n x) T = s := by
    ext z
    rw [mem_band_support hfin,hs]
  have hv : bandSigma S W x (gapBaseNormal S x x) T (1/2) (T/4) =
      bandSigma S W x (n x) T (1/2) (T/4) := by
    rcases hn with h|h
    · rw [h]
    rw [h,band_sigma_neg hfin,show (1:ℝ)-1/2 = 1/2 by ring]
  rw [hv,bandSigma,intervalMass,heq]
  refine Finset.sum_congr ?_ ?_
  · ext y
    rw [Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun hy => ?_
    rw [ha y hy,abs_le,show (0:ℝ) - 1/2 * (T/4) = -(T/8) by ring,
      show (0:ℝ) + (1-1/2)*(T/4) = T/8 by ring]
  intro y hy
  rw [ha y (Finset.mem_filter.mp hy).1]

end RemovableSingularityLean.Weights
