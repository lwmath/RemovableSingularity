/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandRareProfile
public import RemovableSingularityLean.Weights.BandRareWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing the exceptional estimate to the actual later weight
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

open scoped ENNReal
local notation "E" => ENNReal.ofReal
variable {α ε c J D H η τ : ℝ} {k φ : ℝ → ℝ} {j : ℕ}

theorem band_rare_transfer {U V P : E3 → ℝ} {A F : Set E3} {L K : ℝ}
    (hA : MeasurableSet A) (hη : η ≤ 1) (hD : 0 ≤ D)
    (hU : (∫⁻ y in A ∩ F, E (U y) ∂radialMeasure) ≤ E K)
    (h : ∀ x ∈ A, let d := relativeCurvatureRadius S x
      bandCutoff L ≤ d ∧ d ≤ 1 ∧ 0 ≤ U x ∧ 0 ≤ V x ∧
        V x ≤ D * exp (2*c*L) * U x ∧ P x ≤ d ^ (-η)) :
    (∫⁻ x in A ∩ F, E (V x * relativeCurvatureRadius S x ^ (-2 : ℝ) * P x)
      ∂radialMeasure) ≤ E (D * (exp (2*c*L) * exp ((3/1000)*L) * K)) := by
  let R := D * exp (2*c*L) * exp ((3/1000)*L)
  have hR : 0 ≤ R := by unfold R; positivity
  rw [show D * (exp (2*c*L) * exp ((3/1000)*L) * K) = R*K by unfold R;ring,
    ENNReal.ofReal_mul hR]
  refine le_trans ?_ (mul_le_mul_right hU (E R))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have hae : ∀ᵐ x ∂radialMeasure.restrict (A ∩ F), x ∈ A :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (ae_restrict_mem hA)
  filter_upwards [hae] with x hx
  obtain ⟨hl,hu,_,hv,hv',hp⟩ := h x hx
  rw [← ENNReal.ofReal_mul hR,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (band_rare_profile hl hu hη hp) hv).trans
    ((mul_le_mul_of_nonneg_right hv' (exp_pos _).le).trans_eq (by unfold R; ring))

theorem band_rare_update {C : ℝ} (hd : ∀ l, 0 < δ l)
    (hstep : ∀ l : ℕ, 1 ≤ l → δ (l+1) / δ l ≤ 1 / 4) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hD : 0 ≤ C ^ c / (1 - 3*τ)) (hij : i < j)
    (hx : x ∈ S ∩ countBand M j)
    (hcut : bandCutoff (δ j*M) ≤ relativeCurvatureRadius S x) :
    let U := bandIterate S α ε M δ k J c
    0 ≤ U i x →
    (∀ l < j, bandStepCosts S M δ l (initialWeight S α ε M) (U l) k α J c φ η C H τ) →
    0 ≤ U j x ∧ U j x ≤ (C ^ c / (1 - 3*τ))^(j-i) *
      exp (2*c*(δ (i+1)*M)) * U i x := by
  intro U hi hcost
  have H' (l) (hl : l < j) :=
    (hcost l hl).2.2.2.1 x (band_rare_nesting hd hstep hM hl hx hcut).2.2
  constructor
  · obtain _|l := j
    · omega
    exact (H' l (Nat.lt_succ_self _)).1.le
  exact band_rare_later (U := fun l => U l x) hd hstep hM hc hD hij.le hi
    (fun l _ hl => (H' l hl).2)


end RemovableSingularityLean.Weights
