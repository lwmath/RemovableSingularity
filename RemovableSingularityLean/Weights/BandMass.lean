/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDomain
public import RemovableSingularityLean.OrderedLine.Crossing

/-!
# The masses on a normal segment

§6. The fallback in the total definition of the finite
set is excluded on every count by band_domains.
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


open OrderedLine

@[expose] noncomputable def bandSupport (S : Set E3) (x n : E3) (T : ℝ) : Finset ℝ := by
  classical
  exact if h : (bandAtoms S x n T).Finite then h.toFinset else ∅

theorem mem_band_support {S : Set E3} {x n : E3} {T : ℝ}
    (h : (bandAtoms S x n T).Finite) (t : ℝ) :
    t ∈ bandSupport S x n T ↔ t ∈ bandAtoms S x n T := by
  simp [bandSupport,h]

@[expose] noncomputable def bandMass (W : E3 → ℝ) (x n : E3) (t : ℝ) : ℝ :=
  W (bandPoint x n t)

theorem band_mass_zero (W : E3 → ℝ) (x n : E3) : bandMass W x n 0 = W x := by
  simp [bandMass,bandPoint]

@[expose] noncomputable def bandSigma (S : Set E3) (W : E3 → ℝ) (x n : E3)
    (T u t : ℝ) : ℝ :=
  intervalMass (bandSupport S x n T) (bandMass W x n) 0 u t

theorem band_support_neg {S : Set E3} {x n : E3} {T : ℝ}
    (h : (bandAtoms S x n T).Finite) :
    bandSupport S x (-n) T = (bandSupport S x n T).image Neg.neg := by
  have he (t : ℝ) : t ∈ bandAtoms S x (-n) T ↔ -t ∈ bandAtoms S x n T := by
    simp [bandAtoms,bandPoint,neg_mul]
  have h' : (bandAtoms S x (-n) T).Finite :=
    (h.preimage neg_injective.injOn).subset fun t ht => (he t).mp ht
  ext t
  rw [mem_band_support h',he,← mem_band_support h,Finset.mem_image]
  exact ⟨fun ht => ⟨-t,ht,neg_neg t⟩,by rintro ⟨z,hz,rfl⟩;simpa using hz⟩

theorem band_sigma_neg {S : Set E3} {x n : E3} {T : ℝ}
    (h : (bandAtoms S x n T).Finite) (W : E3 → ℝ) (u t : ℝ) :
    bandSigma S W x (-n) T u t = bandSigma S W x n T (1-u) t := by
  unfold bandSigma intervalMass
  rw [band_support_neg h,Finset.filter_image,Finset.sum_image neg_injective.injOn]
  simp only [zero_sub,zero_add,neg_le_neg_iff,neg_le,sub_sub_cancel,
    bandMass,bandPoint,neg_mul,neg_smul,smul_neg,neg_neg]
  simp only [and_comm]

end RemovableSingularityLean.Weights
