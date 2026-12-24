/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandPathHit
public import RemovableSingularityLean.Weights.BandHitError
public import RemovableSingularityLean.Weights.BandNeighbors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Differential and curvature radius of a hit beyond the cutoff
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

theorem band_path_differential (hs : embedded_surface S) (h : bandNeighbors S)
    (hd : ∀ i, 0 < δ i) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x p n s a,
      bandPathFrame S M δ i x p n s a → ∀ j ∈ s, |a j x| ≤ bandIntermediate (δ (i+1)*M) →
      let f := bandHit p (n ∘ p) (fun k => a k ∘ p) j
      let r := fun y : E3 => cappedRadius S (‖y‖ / 100) y
      ‖f x - x‖ ≤ ε * ‖x‖ ∧ |r (f x) / r x - 1| ≤ ε ∧
      ‖fderiv ℝ f x - svProj (gapBaseNormal S x x)‖ ≤ ε := by
  obtain ⟨_,_,_,_,hcomp⟩ := h
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  filter_upwards [hcomp _ (hd (i+1)) 1 (ε/2) (by positivity),
    eventually_ge_atTop ((-(2000/51) * log ε) / δ (i+1))] with M hm hM
  have hsmall : bandIntermediate (δ (i+1)*M) ≤ ε := by
    rw [band_intermediate,← le_log_iff_exp_le hε]
    linarith only [(div_le_iff₀' (hd (i+1))).mp hM]
  intro x p n s a hf j hj ht f r
  have hx := hf.1
  have hpx := hf.2.2.2.1
  have hr : 0 < ‖x‖ := hx.1.2.1
  have hr' : 0 < ‖p x‖ := by rwa [hpx]
  have hs' := cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx.1.1
  have hu : ‖n x‖ = 1 := by
    have H := norm_gapBaseNormal hs hx.1.1
    rcases (hf.2.1.2.2.2.2.self_of_nhdsWithin hx.1.1).1 with h|h <;>
      simpa only [h,norm_neg] using H
  have he : ‖f x - x‖ ≤ 1 * bandIntermediate (δ (i+1)*M) * ‖x‖ := by
    simp only [f,bandHit,bandPoint,Function.comp_apply,hpx,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_mul,abs_norm,hu,mul_one,one_mul]
    exact mul_le_mul_of_nonneg_right ht hr.le
  have hh := hm x ⟨hx.1.1,count_band_subset _ _ hx.1.2⟩
  have hf' : f x ∈ S := by
    simpa only [f,bandHit,Function.comp_apply,hpx] using (hf.2.2.1 j hj).1.1
  have hcut : bandCutoff (δ (i+1)*M) / 40 ≤ relativeCurvatureRadius S x := by
    have hc : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
    linarith only [hx.2.resolve_left (by omega),hc]
  refine ⟨he.trans (mul_le_mul_of_nonneg_right (by rwa [one_mul]) hr.le),
    (hh.1 hcut _ hf' he).2.trans (by linarith only [hε]),?_⟩
  obtain ⟨hpc,hmem,_,hdp⟩ := hf.2.2.2.2
  by_cases hj0 : j = 0
  · subst j
    have hp : Tendsto p (𝓝 x) (𝓝[S] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hpc.continuousAt.tendsto,hmem⟩
    have hz : f =ᶠ[𝓝 x] p := by
      filter_upwards [hp.eventually hf.2.1.2.2.2.2] with z h
      simp only [f,bandHit,Function.comp_apply,bandPoint,h.2.1,zero_mul,zero_smul,add_zero]
    rw [(hdp.congr_of_eventuallyEq hz).fderiv,sub_self,norm_zero]
    exact hε.le
  obtain ⟨ha,hn,hv,hsign,hpos,hsize,hc,e,he',he'',hvec,hmy⟩ :=
    band_path_hit hf hj hj0 ht
  have hwall := hh.2 hc e he'' _ hpos hsize hmy
  exact (band_displacement hpx hmem hpc hn hsign hr' ha hv hs hx.1.1 hdp
    (by positivity) (by linarith only [hs']) he' hvec hwall).trans (by linarith)


end RemovableSingularityLean.Weights
