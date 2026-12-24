/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandDisplacement
public import RemovableSingularityLean.Weights.BandFrame
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.Weights.InitialEnlarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform differential estimate over every count segment

§6. One threshold works for all levels up to the
given index, all centers, either normal and all labels, including
the center and both endpoints.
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

open InnerProductSpace
local notation "Form" => E3 →L[ℝ] ℝ

open NormedSpace
variable {S : Set E3} {p n : E3 → E3} {x e : E3} {b t ε : ℝ} {a : E3 → ℝ}

theorem band_hit_differential (hs : embedded_surface S) (h : bandNeighbors S)
    {δ : ℕ → ℝ} (hd : ∀ i, 0 < δ i) (N : ℕ) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
      ∀ p n s a, bandFrame S M δ i x p n s a → ∀ y ∈ s,
        let f := bandHit p n a y
        ‖f x - x‖ ≤ ε * ‖x‖ ∧
        ‖fderiv ℝ f x - svProj (gapBaseNormal S x x)‖ ≤ ε := by
  obtain ⟨C,K,_,_,hcomp⟩ := h
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  filter_upwards [hcomp _ (hd (i+1)) 1 (ε/2) (by positivity),band_length_small (hd (i+1)),
    eventually_ge_atTop ((-20 * log ε) / δ (i+1))] with M hm hT hM
  have hsmall : bandLength (δ (i+1)*M) ≤ ε := by
    rw [bandLength,← le_log_iff_exp_le hε]
    linarith only [(div_le_iff₀' (hd (i+1))).mp hM]
  intro x hx p n s a hf y hy f
  obtain ⟨hpx,hpc,hmem,_,hdp,hn,hsign,_,ha,heq,hzero,hc,_⟩ := hf
  have hr : 0 < ‖p x‖ := by rw [hpx]; exact hx.1.2.1
  have hn' := hsign.self_of_nhds
  rw [hpx] at hn'
  have hu : ‖n x‖ = 1 := by
    have hu' := norm_gapBaseNormal hs hx.1.1
    rcases hn' with h'|h' <;> simpa only [h',norm_neg] using hu'
  have ht := ((ha _).mp hy).1
  constructor
  · simp only [f,bandHit,bandPoint,heq y hy,hpx,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_mul,abs_norm,hu,mul_one]
    exact mul_le_mul_of_nonneg_right (ht.trans hsmall) (norm_nonneg _)
  by_cases hy0 : y = 0
  · subst y
    have hh : f =ᶠ[𝓝 x] p := by
      filter_upwards [hzero] with z hz
      simp only [f,bandHit,bandPoint,hz,zero_mul,zero_smul,add_zero]
    rw [(hdp.congr_of_eventuallyEq hh).fderiv,sub_self,norm_zero]
    exact hε.le
  obtain ⟨e,he,hvec⟩ : ∃ e : E3, (e = n x ∨ e = -n x) ∧
      (|a y x| * ‖p x‖) • e = (a y x * ‖p x‖) • n x := by
    rw [heq y hy]
    rcases lt_or_gt_of_ne hy0 with hneg|hpos
    · exact ⟨-n x,Or.inr rfl,by rw [abs_of_neg hneg,neg_mul,neg_smul,smul_neg,neg_neg]⟩
    exact ⟨n x,Or.inl rfl,by rw [abs_of_pos hpos]⟩
  have he' : e = gapBaseNormal S x x ∨ e = -gapBaseNormal S x x := by
    rcases hn' with h'|h' <;> rcases he with he|he <;> simp [h',he]
  have hx' := count_band_subset _ _ hx.1.2
  have hr' : 0 < ‖x‖ := hx.1.2.1
  have hs' := cappedRadius_pos hs (by positivity : 0 < ‖x‖ / 100) hx.1.1
  have hcut := hx.2.resolve_left (by omega)
  have hc' : 0 < bandCutoff (δ (i+1)*M) := Real.exp_pos _
  obtain ⟨hu',_,hv,_⟩ := hc y hy
  have hwall := (hm x ⟨hx.1.1,hx'⟩).2 (by linarith only [hcut,hc']) e he'
    (|a y x| * ‖p x‖) (mul_pos (abs_pos.mpr ((heq y hy).trans_ne hy0)) hr)
    (by rw [one_mul,hpx,heq y hy]; exact mul_le_mul_of_nonneg_right (ht.trans hT.2) (norm_nonneg _))
    (by rw [hvec]; exact (show x + (a y x * ‖p x‖) • n x ∈ S from by
      simpa only [bandHit,bandPoint,hpx] using hv.self_of_nhds))
  exact (band_displacement hpx hmem hpc hn hsign hr hu' hv hs hx.1.1 hdp
    (by positivity) (by linarith only [hs']) he hvec hwall).trans (by linarith)

end RemovableSingularityLean.Weights
