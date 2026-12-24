/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRarePatch
public import RemovableSingularityLean.Weights.BandRareCover
public import RemovableSingularityLean.OneSidedCurvature.TubeBallPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summing the local exceptional bound without a factor for the number of sheets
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

open AffineMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "s₀" => cappedRadius S (‖x‖ / 100) x

variable {e : E3} {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ} {a₀ : ℝ}

variable {c y w : E3} {C K b : ℝ}

open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

theorem band_rare_union {ι : Type*} (F : Finset ι) (V : ι → Set E3) (f : E3 → ℝ≥0∞) :
    (∫⁻ y in ⋃ j ∈ F, V j, f y ∂radialMeasure) ≤
      ∑ j ∈ F, ∫⁻ y in V j, f y ∂radialMeasure := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
    rw [Finset.sum_insert hj,Finset.set_biUnion_insert]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

theorem band_rare_sum {A : Set E3} {D J : ℝ} (hs : embedded_surface S)
    (hA : MeasurableSet A) (hr : 0 < ‖x‖) (hD : 0 < D) (hB : 0 ≤ B)
    (hf : bandFrame S M δ i x p n s a)
    (hex : x ∈ bandExceptional S W θ (δ (i+1)*M) J) :
    let L := δ (i+1)*M
    let T := bandLength L
    let F := s.filter (fun j => |a j x| ≤ T/8)
    let z := fun j => bandHit p n a j x
    let U := fun j => {y ∈ S | intrinsicEDist S (z j) y < E (T*‖x‖)}
    (∀ y ∈ A, ∃ j ∈ F, y ∈ U j) →
    (∀ j ∈ F, 0 ≤ W (z j) ∧ μ (U j) ≤ E (B * (T * ‖x‖)^2) ∧
      ∀ y ∈ A ∩ U j, ‖x‖ ≤ 2*‖y‖ ∧ W y ≤ D * W (z j)) →
    (∫⁻ y in A, E (W y) ∂radialMeasure) ≤
      E ((4*D*B*T^2) * exp (-L + 2*J + θ*(1/20)*L)) := by
  intro L T F z U hcov hcost
  have hm : ∑ j ∈ F, W (z j) ≤ exp (-L + 2*J + θ*(1/20)*L) := by
    change bandSigma S W x (gapBaseNormal S x x) T (1/2) (T/4) ≤ _ at hex
    exact (band_middle_mass hf W).symm.trans_le hex
  have hsub : A ⊆ ⋃ j ∈ F, A ∩ U j := by
    intro y hy
    obtain ⟨j,hj,h⟩ := hcov y hy
    exact mem_iUnion₂.mpr ⟨j,hj,hy,h⟩
  have hc : 0 ≤ 4*D*B*T^2 := by positivity
  refine (lintegral_mono_set hsub).trans ((band_rare_union F (fun j => A ∩ U j)
    (fun y => E (W y))).trans (le_trans ?_
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm hc))))
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun j hj => mul_nonneg hc (hcost j hj).1)]
  refine Finset.sum_le_sum ?_
  intro j hj
  obtain ⟨hz,ha,hh⟩ := hcost j hj
  exact band_rare_patch (hA.inter (tube_ball_measurable hs (z j) (T*‖x‖))) hr hD hz
    ((measure_mono inter_subset_right).trans ha) hh


end RemovableSingularityLean.Weights
