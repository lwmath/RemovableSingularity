/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import RemovableSingularityLean.LocalGeometry.SVJet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compactly supported tests across coordinate patches

§2. Uniformly bounded tangential jets over a common compact set
give an integrable bound for any continuous density vanishing on the
zero jet. No global bound on the coefficients near the puncture is needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

variable {M : Set E3}

/-- Integrability on a finite-area window from a bound on the compact support. -/
theorem sv_integrable {k : Set E3} {f : E3 → ℝ}
    (hM : MeasurableSet M) (hμ : surfaceMeasure E3 M < ∞) (hc : ContinuousOn f M)
    (hk : IsCompact k) (hkm : k ⊆ M) (hs : ∀ y ∈ M, f y ≠ 0 → y ∈ k) :
    IntegrableOn f M (surfaceMeasure E3) := by
  obtain ⟨K, hK⟩ := hk.exists_bound_of_continuousOn (hc.mono hkm)
  refine IntegrableOn.of_bound hμ (hc.aestronglyMeasurable hM) (max K 0) ?_
  filter_upwards [ae_restrict_mem hM] with y hy
  by_cases h : f y = 0
  · rw [h, norm_zero]
    exact le_max_right _ _
  · exact (hK y (hs y hy h)).trans (le_max_left _ _)

/-- Convergence of first-order densities and integrability of the limit,
using relative tangential derivatives on the entire surface window. -/
theorem sv_limit {N : E3 → E3} {u : E3 → ℝ} {J : E3 × (ℝ × E3) → ℝ}
    (hM : MeasurableSet M) (hμ : surfaceMeasure E3 M < ∞)
    (hc : ContinuousOn J (M ×ˢ univ)) (hz : ∀ y ∈ M, J (y, 0) = 0)
    {v : ℕ → E3 → ℝ} {k : Set E3} {C : ℝ} (hk : IsCompact k) (hkm : k ⊆ M)
    (hv : ∀ n, ContinuousOn (svJet M N (v n)) M)
    (hb : ∀ n, ∀ y ∈ M, ‖svJet M N (v n) y‖ ≤ C)
    (hs : ∀ n, ∀ y ∈ M, v n y ≠ 0 → y ∈ k)
    (ht : ∀ᵐ y ∂(surfaceMeasure E3).restrict M,
      Tendsto (fun n => svJet M N (v n) y) atTop (𝓝 (svJet M N u y))) :
    let T := fun (w : E3 → ℝ) y => J (y, svJet M N w y)
    IntegrableOn (T u) M (surfaceMeasure E3) ∧
      Tendsto (fun n => ∫ y in M, T (v n) y ∂surfaceMeasure E3) atTop
        (𝓝 (∫ y in M, T u y ∂surfaceMeasure E3)) := by
  intro T
  have hm (n) : AEStronglyMeasurable (T (v n)) ((surfaceMeasure E3).restrict M) :=
    (hc.comp (continuousOn_id.prodMk (hv n)) (fun _ hy => ⟨hy, mem_univ _⟩)).aestronglyMeasurable hM
  have hlim : ∀ᵐ y ∂(surfaceMeasure E3).restrict M,
      Tendsto (fun n => T (v n) y) atTop (𝓝 (T u y)) := by
    filter_upwards [ht, ae_restrict_mem hM] with y ht' hy
    have hj : Tendsto (fun n => (y, svJet M N (v n) y)) atTop
        (𝓝[M ×ˢ univ] (y, svJet M N u y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds ht',
        Eventually.of_forall fun _ => ⟨hy, mem_univ _⟩⟩
    exact (hc _ ⟨hy, mem_univ _⟩).tendsto.comp hj
  let B := closedBall (0 : ℝ × E3) C
  obtain ⟨K, hK⟩ := (hk.prod (isCompact_closedBall (0 : ℝ × E3) C)).exists_bound_of_continuousOn
    (hc.mono (prod_mono hkm (subset_univ B)))
  have hG : IntegrableOn (fun _ => max K 0) M (surfaceMeasure E3) := integrableOn_const hμ.ne
  have hbound (n) : ∀ᵐ y ∂(surfaceMeasure E3).restrict M, ‖T (v n) y‖ ≤ max K 0 := by
    filter_upwards [ae_restrict_mem hM] with y hy
    by_cases h : y ∈ k
    · refine (hK (y, svJet M N (v n) y) ⟨h, ?_⟩).trans (le_max_left _ _)
      rw [mem_closedBall, dist_zero_right]
      exact hb n y hy
    · have hzero : ∀ᶠ z in 𝓝[M] y, v n z = 0 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds h)] with z hz' hzk
        exact Classical.byContradiction fun hne => hzk (hs n z hz' hne)
      unfold T
      rw [sv_jet_zero hzero hy, hz y hy, norm_zero]
      exact le_max_right _ _
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hm hlim,
    hasFiniteIntegral_of_dominated_convergence hG.hasFiniteIntegral hbound hlim⟩,
    tendsto_integral_of_dominated_convergence (fun _ => max K 0) hm hG hbound hlim⟩

end RemovableSingularityLean.LocalGeometry
