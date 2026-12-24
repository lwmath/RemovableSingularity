/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScalePull
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute continuity up to both radial endpoints

§7. On almost every angular slice take the same
subsequence for the integral convergence and the pointwise values.
The polar cell excludes the lower endpoint, so fill its derivative
by the actual value there. This does not change any integral.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set Metric MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry
open scoped Topology ENNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


variable {I : Set Q} {X W : Q → E3} {S : Set E3} {G : E3 → E3} {C : ℝ≥0∞}
local notation "ν" => volume.restrict I


theorem band_curl_scale_slice (hm : MeasurableSet I) (hi : volume I < ⊤)
    (hx : ContinuousOn X I) (hw : ContinuousOn W I) (hw' : ∀ q ∈ I, ‖W q‖ = 1)
    (hc : C ≠ ⊤) (hle : Measure.map X ν ≤ C • (μ).restrict S)
    {ψ : ℕ → E3 → ℝ} {f : E3 → ℝ} (hψ : ∀ n, ContDiff ℝ 1 (ψ n))
    (hf : ∀ n, MemLp (gradient (ψ n)) 2 ((μ).restrict S))
    (hg : MemLp G 2 ((μ).restrict S))
    (ht : Tendsto (fun n => eLpNorm (gradient (ψ n) - G) 2 ((μ).restrict S)) atTop (𝓝 0)) :
    ∀ᵐ θ : ℝ, ∀ a b : ℝ, a ≤ b → {t | (t,θ) ∈ I} = Ioc a b →
      (∀ t ∈ Icc a b, HasDerivAt (fun r => X (r,θ)) (W (t,θ)) t) →
      (∀ t ∈ Icc a b, Tendsto (fun n => ψ n (X (t,θ))) atTop (𝓝 (f (X (t,θ))))) →
      AbsolutelyContinuousOnInterval (fun r => f (X (r,θ))) a b ∧
        ∀ᵐ t : ℝ, t ∈ Ioo a b →
          HasDerivAt (fun r => f (X (r,θ))) ⟪G (X (t,θ)),W (t,θ)⟫ t := by
  let V := fun n => I.indicator (fun q => ⟪gradient (ψ n) (X q),W q⟫)
  let H := I.indicator (fun q => ⟪G (X q),W q⟫)
  obtain ⟨hH,hV,hlim⟩ := band_curl_scale_pull (F := fun n => gradient (ψ n))
    hm hi hx hw hw' hc hle hf hg ht
  obtain ⟨j,hj,hj'⟩ := band_moment_slice_subseq (fun n => (hV n).sub hH) hlim
  filter_upwards [hj', hH.prod_left_ae, ae_all_iff.mpr (fun n => (hV n).prod_left_ae)]
    with θ hθ hgθ hvθ a b hab he hd hval
  let Z := fun n t => if t = a then ⟪gradient (ψ (j n)) (X (t,θ)),W (t,θ)⟫ else V (j n) (t,θ)
  have heq (n) : Z n =ᵐ[volume] fun t => V (j n) (t,θ) := by
    filter_upwards [volume.ae_ne a] with t ht
    exact ite_eq_right ht
  have hZ (n) : Integrable (Z n) := (hvθ (j n)).congr (heq n).symm
  have hu (t) (ht' : t ∈ Icc a b) := (hval t ht').comp hj.tendsto_atTop
  have hd' (n) (t) (ht' : t ∈ Icc a b) :
      HasDerivAt (fun r => ψ (j n) (X (r,θ))) (Z n t) t := by
    have hh : Z n t = ⟪gradient (ψ (j n)) (X (t,θ)),W (t,θ)⟫ := by
      by_cases h : t = a
      · exact ite_eq_left h
      have h' : (t,θ) ∈ I := by
        change t ∈ {r | (r,θ) ∈ I}
        rw [he]
        exact ⟨lt_of_le_of_ne ht'.1 (Ne.symm h),ht'.2⟩
      exact (ite_eq_right h).trans (indicator_of_mem h' _)
    rw [hh,inner_gradient_left]
    exact ((hψ (j n)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hd t ht')
  have hl : Tendsto (fun n => ∫ t, ‖Z n t - H (t,θ)‖) atTop (𝓝 0) := by
    refine hθ.congr fun n => integral_congr_ae ?_
    filter_upwards [heq n] with t ht'
    exact congrArg (fun z => ‖z - H (t,θ)‖) ht'.symm
  obtain ⟨hac,hder⟩ := band_moment_slice_limit (G := Z) (g := fun t => H (t,θ))
    (u := fun n t => ψ (j n) (X (t,θ))) (y := fun t => f (X (t,θ)))
    hab hgθ hZ hu hd' hl
  refine ⟨hac,?_⟩
  filter_upwards [hder] with t ht' h
  have h' : (t,θ) ∈ I := by
    change t ∈ {r | (r,θ) ∈ I}
    rw [he]
    exact Ioo_subset_Ioc_self h
  simpa only [H,indicator_of_mem h'] using ht' h

end RemovableSingularityLean.Weights
