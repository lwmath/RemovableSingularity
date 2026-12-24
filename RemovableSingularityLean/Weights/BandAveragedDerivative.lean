/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandBiasMeasurable
import RemovableSingularityLean.Weights.BandUniform
import RemovableSingularityLean.Weights.BandMotion
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating under the bias integral

§6. A single bound on the differences works for
all biases, including those with ties. Only the pointwise
derivative uses the exclusion of finitely many biases.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set MeasureTheory OrderedLine
open scoped Topology Interval

open Finset

variable {s : Finset ℝ} {i : ℝ}
  {k : ℝ → ℝ} {B θ T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem band_averaged_deriv {L J : ℝ} (hθ : 0 < θ) (ht : 0 < T)
    (hk : Continuous k) (hs : Function.support k ⊆ Icc (L-J) (L+J))
    (hn : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    {a m : ℝ → X → ℝ} (hi : i ∈ s)
    (ha : Set.InjOn (fun y => a y x) s) (h0 : ∀ᶠ z in 𝓝 x, a i z = 0)
    (hm : ∀ᶠ z in 𝓝 x, ∀ y ∈ s, 0 < m y z) (hc : ∀ y ∈ s, ContinuousAt (a y) x)
    {V D : ℝ → X →L[ℝ] ℝ}
    (hv : ∀ y ∈ s, HasFDerivAt (fun z => log (m y z)) (V y) x)
    (hd : ∀ y ∈ s, y ≠ i → HasFDerivAt (fun z => log |a y z|) (D y) x) :
    let F := fun z (u : Bias) =>
      bandRunning k θ s (fun y => entryTime 0 (a y z) u) (fun y => m y z) T
    let G := bandDifferential k θ s i (fun y => a y x) (fun y => m y x) T V D
    Integrable G biasMeasure ∧
      HasFDerivAt (fun z => ∫ u, F z u ∂biasMeasure) (∫ u, G u ∂biasMeasure) x := by
  intro F G
  have hint : Integrable k :=
    hk.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc hs)
  have he (z) (ha' : Set.InjOn (fun y => a y z) s) (h0' : a i z = 0)
      (hm' : ∀ y ∈ s, 0 < m y z) : Integrable (F z) biasMeasure := by
    obtain ⟨w, hw, hw'⟩ := band_uniform_labels ha' hm'
    have hz : 0 ∈ s.image fun y => a y z := mem_image.mpr ⟨i,hi,h0'⟩
    have hh := (integrable_log_firstCrossing hw' hz hθ
      (WithTop.coe_pos.mpr ht) hk hs).integral_prod_left
    refine ((hh.sub (integrable_const (log T))).const_mul θ).congr (Eventually.of_forall ?_)
    exact fun u => (band_uniform_running ha' hz hw hw' hθ ht hk hs hone u).2.symm
  obtain ⟨C,_,hb⟩ := band_motion hθ hi ha h0 hc (m := m)
    (fun y hy => (hv y hy).differentiableAt) (fun y hy h => (hd y hy h).differentiableAt)
  have hh : ∀ᶠ z in 𝓝 x, Integrable (F z) biasMeasure ∧
      ∀ u, ‖F z u - F x u‖ ≤ C * ‖z - x‖ := by
    filter_upwards [hb,h0,hm] with z h h0z hmz
    obtain ⟨ha',hside,hmass,hdist⟩ := h
    refine ⟨he z ha' h0z hmz,fun u => ?_⟩
    rw [Real.norm_eq_abs]
    exact band_uniform hi ha' ha h0z h0.self_of_nhds hside hmz hm.self_of_nhds
      hmass hdist hθ ht hk hs hn hone u
  exact hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F) (F' := G)
    (bound := fun _ => C) hh (fun _ hz => hz.1.aestronglyMeasurable)
    hh.self_of_nhds.1 (band_bias_measurable hk hint θ s i _ _ T V D).aestronglyMeasurable
    (Eventually.of_forall fun u _ hz => hz.2 u) (integrable_const _)
    (band_bias_deriv hk hint (fun _ h => (hs h).2) hone hθ ht hi ha h0 hm hc hv hd)

end RemovableSingularityLean.Weights
