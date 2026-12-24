/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module


public import RemovableSingularityLean.Weights.BandEndIntegral
public import RemovableSingularityLean.Weights.BandEndRate
public import RemovableSingularityLean.Weights.BandBaseError
import Mathlib.Tactic.Ring

/-!
# Uniform fourth inverse moments at both ends

§6. Sum all earlier multiplicative losses before using
the exponential decay of the initial weight. The threshold may
depend on the number of steps and the normalization bound.
-/


public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

open InnerProductSpace MeasureTheory
local notation "Form" => E3 →L[ℝ] ℝ

variable {S U : Set E3} {p n : E3 → E3} {x : E3} {W : E3 → ℝ}
  {s : Finset ℝ} {a : ℝ → E3 → ℝ} {k : ℝ → ℝ} {θ L J c : ℝ}
variable {M : ℝ} {δ : ℕ → ℝ} {i : ℕ}
variable {ε B C : ℝ}
open RemovalCriteria
variable {α ρ : ℝ}
variable {z : E3}
variable {η : ℝ} {φ : ℝ → ℝ}
variable {K : ℝ}
variable {D H τ : ℝ} {V : E3 → ℝ}

theorem band_end_finite (hs : embedded_surface S) (hp : proper_in S P₀)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i)
    (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1) / δ i ≤ 1 / 4) (N : ℕ)
    (hsmall : 40 * δ 1 ≤ ε) (hc : 0 ≤ c) (hu : c ≤ 1)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hC : 0 ≤ C) (hD : 0 ≤ D) (hτ : 0 < τ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N,
      let A := D ^ (i+1) * exp (c * (∑ l ∈ Finset.range (i+1), δ (l+1)) * M)
      ∀ W V : E3 → ℝ, (∀ x ∈ S, 0 < W x) →
      IntegrableOn (fun x => W x * relativeCurvatureRadius S x ^ (-(2 + η₀)))
        (S ∩ initialBand M 0) radialMeasure →
      (∀ U : Set E3, MeasurableSet U → U ⊆ initialBand M 0 →
        (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
        (∫ x in S ∩ U, W x * relativeCurvatureRadius S x ^ (-(2 + η₀)) ∂radialMeasure) ≤
          C * exp (-ε*M/5)) →
      Measurable ((countDomain S M δ (i+1)).indicator V) →
      (∀ x ∈ countDomain S M δ (i+1), 0 ≤ V x ∧ V x ≤ A * W x) →
      ∀ U : Set E3, MeasurableSet U → U ⊆ countDomain S M δ (i+1) →
      (∀ x ∈ U, M / 4 ≤ |logRadius x - M|) →
      let f := fun x => V x * relativeCurvatureRadius S x ^ (-4 : ℝ)
      IntegrableOn f U radialMeasure ∧ (∫ x in U, f x ∂radialMeasure) < τ := by
  refine (Finset.eventually_all _).mpr ?_
  intro i hi
  let R := D ^ (i+1) * 10^4 * C
  have he : 0 < ε/10 := by linarith only [hsmall,hd 1]
  have hl : Tendsto (fun M => exp (-ε * M / 10)) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop he)).congr ?_
    intro M
    change exp (-(ε / 10 * M)) = _
    congr 1
    ring
  have hh := hl.const_mul R
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop (0:ℝ),hh.eventually (gt_mem_nhds hτ)] with M hm h
  intro A W V hw hint htail hV hv U hu' hU hend f
  obtain ⟨hg,hg'⟩ := band_end_integral hs hp hη₀ (show 0 ≤ A by unfold A; positivity)
    hw hV hv hint htail U hu' hU hend
  refine ⟨hg,hg'.trans_lt (lt_of_le_of_lt ?_ h)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (band_end_rate hd hstep hsmall hc hu hm i)
    (show 0 ≤ R by unfold R; positivity))
  unfold A R
  exact le_of_eq (by ring)


end RemovableSingularityLean.Weights
