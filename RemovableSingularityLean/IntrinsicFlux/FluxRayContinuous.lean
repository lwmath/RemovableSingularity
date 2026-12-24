/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayMoments
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus

/-!
# The polar formula up to the last minimizing time

§5. On a closed segment past the core the angular speed
is positive. It determines the Jacobi density and a continuous formula
for the defect. Only strict interior values enter the integral.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ


theorem flux_ray_continuous {S : Set E3} {A : Q → E3 × E3} {l d δ θ T : ℝ} {j : ℝ → ℝ}
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d))) (hl : 0 < l) (hT : T < 2*d)
    (hj : ∀ t ∈ Ico 0 (2*d), let L := fderiv ℝ (fun y => (A y).1) (t,θ)
      ⟪L (0,1), L (0,1)⟫ = j t ^ 2 ∧ t/2 ≤ j t) :
    ContinuousOn j (Icc l T) ∧ (∀ t ∈ Icc l T, 0 ≤ j t) ∧
      ContinuousOn (fun t => fluxPolarError A l (t,θ)) (Icc l T) := by
  let W := fun t => massAngular A (t,θ)
  have ht (t) (h : t ∈ Icc l T) : t ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hl.trans_le h.1),h.2.trans_lt hT⟩
  have hw : ContinuousOn W (Icc l T) := by
    intro t h
    have hc : ContinuousAt (massAngular A) (t,θ) :=
      ((hA t (ht t h) θ).2.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    have hg : ContinuousAt (fun r => (r,θ)) t := continuousAt_id.prodMk_nhds continuousAt_const
    have hc' : ContinuousAt W t := Tendsto.comp hc hg
    exact hc'.continuousWithinAt
  have he (t) (h : t ∈ Icc l T) : j t = ‖(W t).1‖ ∧ 0 < j t := by
    have hp := hl.trans_le h.1
    obtain ⟨hg,hb⟩ := hj t ⟨hp.le,h.2.trans_lt hT⟩
    have he := (half_pos hp).trans_le hb
    have hf := ((hA t (ht t h) θ).2.differentiableAt one_ne_zero).hasFDerivAt
    rw [real_inner_self_eq_norm_sq,
      show fderiv ℝ (fun y => (A y).1) (t,θ) = _ from hf.fst.fderiv] at hg
    exact ⟨((sq_eq_sq₀ (norm_nonneg _) he.le).mp hg).symm,he⟩
  refine ⟨hw.fst.norm.congr (fun t h => (he t h).1),fun t h => (he t h).2.le,?_⟩
  have hn (t) (h : t ∈ Icc l T) : ‖(W t).1‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ ((he t h).1 ▸ (he t h).2.ne' : ‖(W t).1‖ ≠ 0)
  exact ((hw.snd.inner (𝕜 := ℝ) hw.fst).div (hw.fst.norm.pow 2) hn).sub
    (continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun _ h => (add_pos hl (hl.trans_le h.1)).ne')

theorem flux_ray_test {S : Set E3} {A : Q → E3 × E3} {l d δ θ T : ℝ} {f : E3 → ℝ}
    (hs : embedded_surface S) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (hl : 0 < l) (hT : T < 2*d) (hf : LocallyLipschitzOn S f) :
    let γ := fun t => (A (t,θ)).1
    (∃ L, LipschitzOnWith L (f ∘ γ) (Icc l T)) ∧
      ContinuousOn (fun t => gapBaseCurvature S (γ t)) (Icc l T) := by
  intro γ
  have ht (t) (h : t ∈ Icc l T) : t ∈ Ioo (-δ) (2*d) :=
    ⟨(neg_lt_zero.mpr hδ).trans (hl.trans_le h.1),h.2.trans_lt hT⟩
  have hc : ContDiffOn ℝ 1 γ (Icc l T) :=
    fun t h => (hA.position (ht t h) θ).2.1.contDiffWithinAt
  have hm : MapsTo γ (Icc l T) S := fun t h => (hA _ (ht t h) θ).1.1
  refine ⟨?_,(RemovalCriteria.continuousOn_gapBaseCurvature hs).comp hc.continuousOn hm⟩
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc l T) isCompact_Icc
  have hi : LocallyLipschitzOn (γ '' Icc l T) f := by
    intro x hx
    obtain ⟨L,V,hV,hL⟩ := hf (hm.image_subset hx)
    exact ⟨L,V,nhdsWithin_mono _ hm.image_subset hV,hL⟩
  obtain ⟨L,hL⟩ := hi.exists_lipschitzOnWith_of_compact (isCompact_Icc.image_of_continuousOn hc.continuousOn)
  exact ⟨L*K,hL.comp hK (mapsTo_image _ _)⟩

end RemovableSingularityLean.IntrinsicFlux
