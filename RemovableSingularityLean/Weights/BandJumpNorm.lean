/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandSurfaceRec
import Mathlib.Tactic.Linarith

/-!
# Norm and terminal bounds in the surface recurrence

§6. The boundary sum only needs estimates
at noncentral labels. The terminal coefficient lies in [0,1].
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

theorem band_jump_norm {b m : ℝ → ℝ} {T : ℝ}
    (hk : Continuous k) (hint : Integrable k)
    (hs : Function.support k ⊆ Iic B) (hone : ∫ v, k v = 1) (hθ : 0 < θ) (ht : 0 < T)
    (hn : ∀ v, 0 ≤ k v) (hm : ∀ y ∈ s, 0 < m y) (hi : 0 ∈ s)
    (ha : Set.InjOn b s) (h0 : b 0 = 0)
    {Y : ℝ → E3} (hC : 0 ≤ C) (hY : ∀ y ∈ s, y ≠ 0 → ‖Y y‖ ≤ C) :
    ‖∫ u, bandA k θ s 0 b m T Y u ∂biasMeasure‖ ≤ C ∧
      (∫ u, bandTerminal k θ s b m T u ∂biasMeasure) ∈ Icc (0:ℝ) 1 := by
  obtain ⟨_,hH,hA,he,hb⟩ := band_averaged_coefficients hk hint hs hone hθ ht hn hm hi ha h0
  refine ⟨?_,by constructor <;> linarith only [hH,hA,he,hb]⟩
  have hh := band_coefficients hk hint hs hone hθ ht hn hm hi ha h0
  have hp (u : Bias) (y) (hy : y ∈ s) (h : y ≠ 0) : 0 < entryTime 0 (b y) u :=
    entryTime_pos (fun h' => h (ha hy hi (h'.trans h0.symm))) u
  have hr (u : Bias) : entryTime 0 (b 0) u = 0 := by rw [h0,entryTime_self]
  refine (norm_integral_le_of_norm_le (integrable_const C) ?_).trans_eq ?_
  · filter_upwards [hh] with u hu
    exact (band_boundary_norm hk hint hn hm hi (r := fun y => entryTime 0 (b y) u) (hr u)
      (hp u) hY).trans (mul_le_of_le_one_left hC ((le_add_of_nonneg_left hu.1).trans hu.2.2.2))
  rw [integral_const,probReal_univ,one_smul]

end RemovableSingularityLean.Weights
