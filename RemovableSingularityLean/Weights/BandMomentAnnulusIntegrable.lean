/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentStability
import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Integrable cutoff terms in the signed and stability estimates

§7. For each fixed annulus the weight
and the inverse radius are bounded on the closed support. No bound
from this compactness argument enters the estimates.
-/

public section

namespace RemovableSingularityLean.Weights

open Real Set RemovalCriteria MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ContDiff

local notation "μ" => surfaceMeasure E3

theorem band_moment_annulus_integrable {S K : Set E3} {c W s : E3 → ℝ}
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (hs : embedded_surface S)
    (hK : IsCompact K) (hsub : K ⊆ S) (hx : ∀ x ∈ K, 0 < ‖x‖)
    (hr : ContinuousOn s K) (hr₀ : ∀ x ∈ K, 0 < s x)
    (hχ : ContinuousOn c S) (hw : ContinuousOn W S)
    (hz : ∀ x ∈ S, c x ≠ 0 ∨ gapBaseGradient S c x ≠ 0 → x ∈ K)
    (hE : IntegrableOn (fluxOrdinaryEnergy S c) S μ) (η t θ τ B D : ℝ) :
    let a := fun x => √(W x * bandPsi φ η t (s x))
    let f := fun x => c x * a x
    let C := fun x => (f x/‖x‖)^2 + (a x * ‖gapBaseGradient S c x‖)^2
    let L := fun x => (B * (2*a x*‖gapBaseGradient S c x‖))^2 +
      (B * (|θ*f x| * ‖x‖⁻¹))^2 + (|τ| * |D*f x|)^2
    IntegrableOn C S μ ∧ IntegrableOn L S μ := by
  intro a f C L
  have hm := measurableSet_gap_surface hs
  have ha : ContinuousOn a K :=
    ((hw.mono hsub).mul ((band_psi_smooth hc η t).continuousOn.comp hr
      (fun x h => hr₀ x h))).sqrt
  let g := fun x => ‖gapBaseGradient S c x‖^2
  let q := fun x => c x^2
  let b := fun x => (1 + gapBaseCurvature S x^2) * q x
  have hb : IntegrableOn b S μ := by
    have hc' : ContinuousOn b S :=
      (continuousOn_const.add ((continuousOn_gapBaseCurvature hs).pow 2)).mul (hχ.pow 2)
    refine hE.mono' (hc'.aestronglyMeasurable hm) ?_
    filter_upwards with x
    unfold fluxOrdinaryEnergy b q
    rw [Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hg : IntegrableOn g S μ :=
    (hE.sub' hb).congr (ae_of_all _ fun _ => add_sub_cancel_right _ _)
  have hq : IntegrableOn q S μ := by
    refine hb.mono' ((hχ.pow 2).aestronglyMeasurable hm) ?_
    filter_upwards with x
    unfold b q
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hi {u v : E3 → ℝ} (hu : IntegrableOn u S μ) (hv : ContinuousOn v K)
      (hu₀ : ∀ x ∈ S, x ∉ K → u x = 0) : IntegrableOn (fun x => v x * u x) S μ := by
    obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hv
    have h' : IntegrableOn (fun x => v x * u x) K μ :=
      (hu.mono_set hsub).bdd_mul (hv.aestronglyMeasurable hK.measurableSet)
        ((ae_restrict_mem hK.measurableSet).mono fun _ h => hA _ h)
    refine ((integrable_indicator_iff hK.measurableSet).mpr h').integrableOn.congr ?_
    filter_upwards [ae_restrict_mem hm] with x hx'
    by_cases h : x ∈ K
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h,hu₀ x hx' h,mul_zero]
  have hq₀ (x) (h : x ∈ S) (h' : x ∉ K) : q x = 0 := by
    have he : c x = 0 := Classical.byContradiction fun hn => h' (hz x h (Or.inl hn))
    simp [q,he]
  have hg₀ (x) (h : x ∈ S) (h' : x ∉ K) : g x = 0 := by
    have he : gapBaseGradient S c x = 0 := Classical.byContradiction fun hn => h' (hz x h (Or.inr hn))
    simp [g,he]
  have h₁ := hi hq ((ha.div continuousOn_id.norm (fun x h => (hx x h).ne')).pow 2) hq₀
  have h₂ := hi hg (ha.pow 2) hg₀
  have h₃ := hi hq (ha.pow 2) hq₀
  constructor
  · refine (h₁.add h₂).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply,Pi.pow_apply,Pi.div_apply,C,f,g,q,id_eq,div_pow,mul_pow]
    ring
  refine (((h₂.const_mul (B^2 * 4)).add (h₁.const_mul (B^2 * θ^2))).add
    (h₃.const_mul (τ^2 * D^2))).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply,Pi.pow_apply,Pi.div_apply,L,f,g,q,id_eq,mul_pow,sq_abs]
  simp only [div_eq_mul_inv]
  ring

end RemovableSingularityLean.Weights
