/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRarePacking
public import RemovableSingularityLean.Weights.BandMomentDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From the local exceptional count to the weight on one dyadic shell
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
open RemovalCriteria
local notation "E" => ENNReal.ofReal

theorem band_rare_shell {A U : Set E3} {j : ℕ} {D : ℝ} (hC : 1 ≤ C)
    (hT : 0 < T) (hT' : T ≤ 1) (hD : 0 ≤ D) (hm : MeasurableSet U)
    (hsub : A ⊆ U) (h : ∀ x ∈ A, ∀ V : Set E3, MeasurableSet V → V ⊆ U →
      (∀ y ∈ V, ‖y-x‖ ≤ T/(8*C)*‖x‖) →
      (∫⁻ y in V, E (W y) ∂radialMeasure) ≤ E (D * T^2)) :
    (∫⁻ y in A ∩ growthAnnulus j, E (W y) ∂radialMeasure) ≤
      E ((64*C)^3 * D / T) := by
  let R := growthRadius j
  let r := T * R / (32*C)
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hR : 0 < R := exp_pos _
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ R := (div_le_iff₀ (by positivity : 0 < 32*C)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hT' hR.le,mul_le_mul_of_nonneg_right hC hR.le,hR])
  obtain ⟨F,hF,hcov,hcard⟩ := band_rare_packing (A := A ∩ growthAnnulus j) hr hr'
    (fun _ hx => hx.2.2)
  let V := fun x => U ∩ closedBall x (2*r)
  have hsub' : A ∩ growthAnnulus j ⊆ ⋃ x ∈ F, V x := by
    intro y hy
    obtain ⟨x,hx,hy'⟩ := hcov y hy
    exact mem_iUnion₂.mpr ⟨x,hx,hsub hy.1,by rwa [mem_closedBall,dist_eq_norm]⟩
  have hbound (x) (hx : x ∈ F) : (∫⁻ y in V x, E (W y) ∂radialMeasure) ≤ E (D*T^2) := by
    refine h x (hF x hx).1 _ (hm.inter measurableSet_closedBall) inter_subset_left ?_
    intro y hy
    rw [← dist_eq_norm]
    refine (mem_closedBall.mp hy.2).trans ?_
    have he : 2*r = T/(8*C)*(R/2) := by unfold r; field_simp; norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_left (hF x hx).2.1.le (by positivity)
  have hb : (F.card : ℝ) ≤ (64*C/T)^3 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hr 3)).mp
    refine hcard.trans_eq ?_
    rw [← mul_pow]
    congr 1
    unfold r
    field_simp
    norm_num
  refine (lintegral_mono_set hsub').trans ((band_rare_union F V
    (fun y => E (W y))).trans ((Finset.sum_le_sum hbound).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ D*T^2)).trans_eq
    (by field_simp)


end RemovableSingularityLean.Weights
