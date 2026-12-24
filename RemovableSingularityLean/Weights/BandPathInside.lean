/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphFoot
public import RemovableSingularityLean.Weights.BandPathTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The endpoint lies in the same graph as the initial hit
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

variable {S : Set E3} {c x e : E3} {j : Plane →ₗᵢ[ℝ] E3}
  {u v H : Plane → ℝ} {b : ℝ} {z : Plane}

local notation "I" => Set.Icc (0:ℝ) 1

theorem band_path_distance {X : ℝ → E3} {L : ℝ} (hX : MapsTo X I S)
    (hd : DifferentiableOn ℝ X I) (hL : 0 ≤ L)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ L) :
    intrinsicEDist S (X 0) (X 1) ≤ ENNReal.ofReal L := by
  let K : ℝ≥0 := ⟨L,hL⟩
  have h : LipschitzOnWith K X I :=
    (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_derivWithin_le hd (fun t ht => hv t ht)
  exact (intrinsicEDist_le_of_lipschitzOnWith zero_le_one hX h).trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right K.coe_nonneg le_rfl))

theorem band_path_inside (hs : embedded_surface S) {X : ℝ → E3} {ℓ : ℝ}
    {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p : ℝ → E3 → E3} {n : E3 → E3}
    {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : ∀ t ∈ I, bandPathFrame S M δ i (X t) (p t) n s a)
    (hd : DifferentiableOn ℝ X I) (hℓ : 0 < ℓ) (hu : ℓ ≤ 1/524288)
    (hv : ∀ t ∈ I, ‖derivWithin X I t‖ ≤ ℓ * cappedRadius S (‖X 0‖ / 100) (X 0))
    {k : ℝ} (hk : k ∈ s)
    (hd' : ∀ t ∈ I, ‖fderiv ℝ (bandHit (p t) (n ∘ p t) (fun l => a l ∘ p t) k) (X t)‖ ≤ 2) :
    let r := cappedRadius S (‖X 0‖ / 100) (X 0)
    let Y := fun t => bandPoint (X t) (n (X t)) (a k (X t))
    intrinsicEDist S (X 0) (X 1) < ENNReal.ofReal (r / 16384 / 2) ∧
    intrinsicEDist S (Y 0) (Y 1) < ENNReal.ofReal (r / 16384 / 8) := by
  intro r Y
  have hx := (hf 0 (left_mem_Icc.mpr zero_le_one)).1
  have h₀ : 0 < ‖X 0‖ := hx.1.2.1
  have hr : 0 < r := cappedRadius_pos hs (by positivity) hx.1.1
  have hX : MapsTo X I S := fun u h => (hf u h).1.1.1
  have hY : MapsTo Y I S := fun u h => ((hf u h).2.2.1 k hk).1.1
  have hl := mul_le_mul_of_nonneg_right hu hr.le
  refine ⟨(band_path_distance hX hd (show 0 ≤ ℓ*r by positivity) hv).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hl,hr])),?_⟩
  let f := fun t => bandHit (p t) (n ∘ p t) (fun l => a l ∘ p t) k
  have hD (t) (h : t ∈ I) : HasDerivWithinAt Y
      (fderiv ℝ (f t) (X t) (derivWithin X I t)) I t := by
    have hc : ContDiffAt ℝ 1 (f t) (X t) := (band_path_map (hf t h) hk).1
    have hT : Tendsto X (𝓝[I] t) (𝓝[S] (X t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hd t h).continuousWithinAt,
        Filter.mem_of_superset self_mem_nhdsWithin (fun _ hu => hX hu)⟩
    refine ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t
      (hd t h).hasDerivWithinAt).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [hT.eventually (hf t h).2.2.2.2.2.2.1] with u hu
    simp only [Y,f,Function.comp_apply,bandHit,hu]
  refine (band_path_distance hY (fun t h => (hD t h).differentiableWithinAt)
    (by positivity : 0 ≤ 2*(ℓ*r)) ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hl,hr]))
  intro t h
  rw [(hD t h).derivWithin (uniqueDiffOn_Icc zero_lt_one t h)]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hd' t h) (hv t h) (norm_nonneg _) zero_le_two)


end RemovableSingularityLean.Weights
