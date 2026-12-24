/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRadialChange
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# The angular derivative of the interior increment

§5. Difference quotients are uniformly bounded on the
fixed radial interval. The limiting angular derivative needs to
exist for almost every radial parameter only.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

theorem flux_increment_integral {P : Q → Cov} {N : Q → E3} {a b c d θ : ℝ} {L : ℝ≥0}
    (hab : a ≤ b) (hθ : θ ∈ Ioo c d)
    (hP : LipschitzOnWith L P (Icc a b ×ˢ Icc c d))
    (hN : LipschitzOnWith L N (Icc a b ×ˢ Icc c d))
    (hint : ∀ φ ∈ Icc c d, IntervalIntegrable (fluxRadialIncrement P N θ φ) volume a b)
    (hp : ∀ᵐ t : ℝ, t ∈ Ioo a b → DifferentiableAt ℝ (fun φ => P (t,φ)) θ)
    (hn : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (fun φ => N (t,φ)) θ)
    (hc : ∀ t ∈ Ioo a b, ContinuousAt (fun φ => deriv (fun u => N (u,φ)) t) θ) :
    HasDerivAt (fun φ => ∫ t in a..b, fluxRadialIncrement P N θ φ t)
      (-(∫ t in a..b, fluxSliceWedge P N t θ)) θ := by
  let R := fluxRadialIncrement P N θ
  let F := fun φ t => R φ t / (φ - θ)
  have he : ∀ᶠ φ in 𝓝[≠] θ, φ ∈ Icc c d :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hθ.1 hθ.2)
  have hz : R θ = 0 := by
    funext t
    simp [R,fluxRadialIncrement]
  have ha : ∀ᵐ t : ℝ, t ∈ uIoc a b → t ∈ Ioo a b := by
    rw [uIoc_of_le hab]
    have h : Ioo a b =ᵐ[volume] Ioc a b := Ioo_ae_eq_Ioc
    filter_upwards [h] with t ht hu
    exact ht.mpr hu
  rw [hasDerivAt_iff_tendsto_slope,← intervalIntegral.integral_neg]
  have hh : Tendsto (fun φ => ∫ t in a..b, F φ t) (𝓝[≠] θ)
      (𝓝 (∫ t in a..b, -fluxSliceWedge P N t θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * L * (L : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [he] with φ hφ
      exact ((intervalIntegrable_iff.mp (hint φ hφ)).div_const (φ-θ)).aestronglyMeasurable
    · filter_upwards [he,self_mem_nhdsWithin] with φ hφ hne
      filter_upwards [ha] with t ht hu
      have hh : φ ≠ θ := hne
      rw [show F φ t = R φ t / (φ - θ) from rfl,norm_div,
        div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hh))]
      exact flux_increment_bound hP hN (ht hu) (Ioo_subset_Icc_self hθ) hφ
    · filter_upwards [ha,hp] with t ht hp' hu
      have hd := flux_increment_deriv (hp' (ht hu)) (hn t (ht hu)) (hc t (ht hu))
      refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' (Eventually.of_forall fun φ => ?_)
      rw [slope_def_field]
      change (R φ t - R θ t) / _ = _
      rw [hz,Pi.zero_apply,sub_zero]
  refine hh.congr' (Eventually.of_forall fun φ => ?_)
  rw [slope_def_field]
  change (∫ t in a..b, R φ t / (φ - θ)) =
    ((∫ t in a..b, R φ t) - (∫ t in a..b, R θ t)) / _
  rw [hz,intervalIntegral.integral_div]
  simp

end RemovableSingularityLean.IntrinsicFlux
