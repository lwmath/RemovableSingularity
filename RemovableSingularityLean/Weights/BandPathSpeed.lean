/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathRec
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Scaled surface derivatives along a lifted path

§6. The path lies in the surface. Composing with the local
retraction preserves its values near each parameter, including the
endpoints of the interval.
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

theorem band_path_speed (ht : t ∈ I) (hX : MapsTo X I S)
    (hd : HasDerivWithinAt X v I t) (hx : 0 < ‖X t‖)
    (hs : ‖v‖ ≤ ℓ * ‖X t‖) (hℓ : 0 ≤ ℓ) {f : E3 → ℝ} {D : Form}
    (he : ∀ᶠ z in 𝓝[S] (X t), p z = z)
    (hf : HasFDerivAt (fun z => f (p z)) D (X t)) (hb : ‖bandRaise (X t) D‖ ≤ B) :
    DifferentiableWithinAt ℝ (fun u => f (X u)) I t ∧
      |derivWithin (fun u => f (X u)) I t| ≤ B * ℓ := by
  have h : Tendsto X (𝓝[I] t) (𝓝[S] (X t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd.continuousWithinAt, Filter.mem_of_superset self_mem_nhdsWithin (fun _ hu => hX hu)⟩
  have hD : HasDerivWithinAt (fun u => f (X u)) (D v) I t := by
    refine (hf.comp_hasDerivWithinAt t hd).congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [h.eventually he] with u hu
    exact congrArg f hu.symm
  have hh : ‖X t‖ * ‖D‖ ≤ B := by
    change ‖‖X t‖ • (toDual ℝ E3).symm D‖ ≤ B at hb
    rwa [norm_smul,Real.norm_of_nonneg hx.le,LinearIsometryEquiv.norm_map] at hb
  refine ⟨hD.differentiableWithinAt,?_⟩
  rw [hD.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht),← Real.norm_eq_abs]
  refine (D.le_opNorm v).trans ((mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans ?_)
  rw [mul_comm ℓ,mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh hℓ

end RemovableSingularityLean.Weights
