/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandConservation
public import RemovableSingularityLean.Weights.BandJumpBound
public import RemovableSingularityLean.Weights.BandSectionMean
import RemovableSingularityLean.Weights.BandBiasMeasurable

/-!
# Interior, boundary and terminal coefficients as functions of the bias

§6. The same coefficient functions act on scalar
and vector fields. The terminal coefficient counts every entry
up to and including the fixed cutoff.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m r : ℝ → ℝ} {a : ℝ → ℝ}

@[expose] noncomputable def bandH (k : ℝ → ℝ) (θ : ℝ) (s : Finset ℝ)
    (a m : ℝ → ℝ) (T : ℝ) (V : ℝ → E) (u : Bias) : E :=
  bandInterior k θ s (fun y => entryTime 0 (a y) u) m T V

@[expose] noncomputable def bandA (k : ℝ → ℝ) (θ : ℝ) (s : Finset ℝ) (i : ℝ)
    (a m : ℝ → ℝ) (T : ℝ) (D : ℝ → E) (u : Bias) : E :=
  bandBoundary k θ s i (fun y => entryTime 0 (a y) u) m T D

@[expose] noncomputable def bandTerminal (k : ℝ → ℝ) (θ : ℝ) (s : Finset ℝ)
    (a m : ℝ → ℝ) (T : ℝ) (u : Bias) : ℝ :=
  cumulative k (-log ((∑ y ∈ s with entryTime 0 (a y) u ≤ T, m y) * T ^ θ))

theorem band_coefficient_measurable (hk : Continuous k) (hint : Integrable k)
    (hθ : 0 < θ) (s : Finset ℝ) (i : ℝ) (a m : ℝ → ℝ) (T : ℝ) (V : ℝ → E) :
    StronglyMeasurable (bandH k θ s a m T V) ∧ StronglyMeasurable (bandA k θ s i a m T V) := by
  constructor
  · unfold bandH
    have hh := (band_bias_measurable hk hint θ s i a m T V (fun _ => 0)).neg
    simpa only [bandDifferential,bandBoundary,smul_zero,sum_const_zero,add_zero,neg_neg,
      Pi.neg_def] using hh
  unfold bandA
  have hh := (band_bias_measurable hk hint θ s i a m T (fun _ => 0) V).const_smul θ⁻¹
  simpa only [bandDifferential,bandInterior,bandMean,smul_zero,sum_const_zero,
    integral_zero,neg_zero,zero_add,inv_smul_smul₀ hθ.ne',Pi.smul_def] using hh

theorem band_coefficients (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : i ∈ s)
    (ha : Set.InjOn a s) (h0 : a i = 0) :
    ∀ᵐ u ∂biasMeasure,
      let H := bandH k θ s a m T (fun _ => (1:ℝ)) u
      let A := bandA k θ s i a m T (fun _ => (1:ℝ)) u
      0 ≤ H ∧ 0 ≤ A ∧ H + A = 1 - bandTerminal k θ s a m T u ∧ H + A ≤ 1 := by
  refine (ae_good_entries (s.image a) 0 (WithTop.coe_pos.mpr ht)).mono ?_
  rintro u ⟨hu,hu'⟩
  let r := fun y => entryTime 0 (a y) u
  have hr : r i = 0 := by simp only [r,h0,entryTime_self]
  have hp (y) (hy : y ∈ s) (h : y ≠ i) : 0 < r y :=
    entryTime_pos (fun h' => h (ha hy hi (h'.trans h0.symm))) u
  have he := band_conservation hk hint hs hone hθ ht hm hi hr hp
    (fun y hy z hz h => ha hy hz (hu (mem_image_of_mem a hy) (mem_image_of_mem a hz) h))
    (fun y hy h => hu' _ (mem_image_of_mem a hy) (congrArg WithTop.some h))
  refine ⟨(band_interior_bound hk hint hs hone hθ ht hm hi hr hn
    (V := fun _ => (1:ℝ)) (C := 1) (fun _ _ => le_of_eq (norm_one))).1,
    band_boundary_nonneg hk hint hn hm hi hr hp,he,he.trans_le ?_⟩
  exact sub_le_self _ (integral_nonneg hn)

end RemovableSingularityLean.Weights
