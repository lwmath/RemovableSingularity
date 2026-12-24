/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareBall
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A separated cover of one shell with centers in the exceptional set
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

theorem band_rare_packing {A : Set E3} {R r : ℝ} (hr : 0 < r) (hr' : r ≤ R)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ F : Finset E3, (∀ x ∈ F, x ∈ A) ∧ (∀ y ∈ A, ∃ x ∈ F, ‖y-x‖ ≤ 2*r) ∧
      (F.card : ℝ)*r^3 ≤ (2*R)^3 := by
  classical
  let ε : ℝ≥0 := ⟨r,hr.le⟩
  have he : ε ≠ 0 := (show 0 < ε from hr).ne'
  have ht : TotallyBounded A := (isCompact_closedBall (0:E3) R).totallyBounded.subset
    (fun x hx => mem_closedBall_zero_iff.mpr (hA x hx))
  obtain ⟨D,hD,hfin,hcover⟩ := Metric.exists_finite_isCover_of_totallyBounded he ht
  have hpack : packingNumber (2*ε) A ≠ ⊤ := ne_of_lt
    ((packingNumber_two_mul_le_externalCoveringNumber ε A).trans_lt
      ((externalCoveringNumber_le_coveringNumber ε A).trans_lt
        ((hcover.coveringNumber_le_encard hD).trans_lt (encard_lt_top_iff.mpr hfin))))
  let U := maximalSeparatedSet (2*ε) A
  have hu : U.Finite := encard_ne_top_iff.mp ((encard_maximalSeparatedSet hpack).trans_ne hpack)
  let F := hu.toFinset
  have hF (x) : x ∈ F ↔ x ∈ U := hu.mem_toFinset
  have hsub (x) (hx : x ∈ F) : x ∈ A := maximalSeparatedSet_subset ((hF x).mp hx)
  have hε : ((2*ε : ℝ≥0) : ℝ) = 2*r := by rw [NNReal.coe_mul,NNReal.coe_ofNat];rfl
  refine ⟨F,hsub,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp
      (isCover_maximalSeparatedSet hpack) hy)
    have hxy := mem_closedBall.mp hd
    rw [dist_eq_norm,hε] at hxy
    exact ⟨x,(hF _).mpr hx,hxy⟩
  have hd : (F : Set E3).PairwiseDisjoint (fun x => ball x r) := by
    intro x hx y hy hne
    have H := isSeparated_maximalSeparatedSet (ε := 2*ε) (A := A)
      ((hF x).mp hx) ((hF y).mp hy) hne
    change ((2*ε : ℝ≥0) : ℝ≥0∞) < edist x y at H
    rw [edist_dist,ENNReal.coe_nnreal_eq,hε,ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)] at H
    exact ball_disjoint_ball (by rw [← two_mul]; exact H.le)
  have hc : (⋃ x ∈ F, ball x r) ⊆ ball (0:E3) (2*R) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith only [hA x (hsub x hx),hr']
  let ν : Measure E3 := volume
  have hR : 0 < R := hr.trans_le hr'
  have hv : (F.card : ℝ≥0∞) * E (r^3) * ν (ball 0 1) ≤ E ((2*R)^3) * ν (ball 0 1) := by
    have H := measure_mono (μ := ν) hc
    rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)] at H
    simpa only [ν.addHaar_ball_of_pos _ hr,ν.addHaar_ball_of_pos _ (by positivity : 0 < 2*R),
      finrank_euclideanSpace_fin,Finset.sum_const,nsmul_eq_mul,mul_assoc] using H
  have h := (ENNReal.mul_le_mul_iff_left (measure_ball_pos ν (0:E3) zero_lt_one).ne'
    measure_ball_lt_top.ne).mp hv
  simpa [hr.le] using ENNReal.toReal_le_of_le_ofReal (by positivity) h


end RemovableSingularityLean.Weights
