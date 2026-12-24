/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCurlScaleSmooth
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# Summing local smooth approximations

§7. Intersect the finitely many relative neighborhoods
before taking the sum. The target function is prescribed only on
the counting domain, including the cap endpoints.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Set Metric LocalGeometry OneSidedCurvature InnerProductSpace MeasureTheory Topology
open scoped RealInnerProductSpace ContDiff ENNReal


local notation "μ" => surfaceMeasure E3

private theorem band_curl_scale_uniform {A : Finset ℝ} {S : Set E3}
    {ψ : ℝ → ℕ → E3 → ℝ} {u : ℝ → E3 → ℝ}
    (hu : ∀ i ∈ A, TendstoUniformlyOn (ψ i) (u i) atTop S) :
    TendstoUniformlyOn (fun n z => ∑ i ∈ A, ψ i n z) (fun z => ∑ i ∈ A, u i z) atTop S := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds.tendstoUniformlyOn_const _
  | @insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem band_curl_scale_sum {A : Finset ℝ} {I : Set E3} {c : E3}
    {f : E3 → ℝ} {u : ℝ → E3 → ℝ}
    (he : f =ᶠ[𝓝[I] c] fun z => ∑ i ∈ A, u i z)
    (hu : ∀ i ∈ A, ∃ U ∈ 𝓝[I] c, ∃ (ψ : ℕ → E3 → ℝ) (L : E3 → E3),
      (∀ n, ContDiff ℝ ∞ (ψ n)) ∧ TendstoUniformlyOn ψ (u i) atTop U ∧
      MemLp L 2 ((μ).restrict U) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L) 2 ((μ).restrict U)) atTop (𝓝 0)) :
    ∃ O : Set E3, IsOpen O ∧ c ∈ O ∧
    ∃ (ψ : ℕ → E3 → ℝ) (L : E3 → E3), (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      TendstoUniformlyOn ψ f atTop (I ∩ O) ∧ MemLp L 2 ((μ).restrict (I ∩ O)) ∧
      Tendsto (fun n => eLpNorm (gradient (ψ n) - L) 2 ((μ).restrict (I ∩ O))) atTop (𝓝 0) := by
  choose! U hU h using hu
  choose! ψ L hc ht hm hd using h
  have ha : ∀ᶠ z in 𝓝[I] c, ∀ i ∈ A, z ∈ U i := (Finset.eventually_all _).mpr hU
  obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (he.and ha)
  obtain ⟨V,hV,hv,hc'⟩ := _root_.mem_nhds_iff.mp hO
  have h (z) (hz : z ∈ I ∩ V) := hsub (show z ∈ O ∩ I from ⟨hV hz.2,hz.1⟩)
  have hU' (i) (hi : i ∈ A) : I ∩ V ⊆ U i := fun z hz => (h z hz).2 i hi
  let v := fun n z => ∑ i ∈ A, ψ i n z
  let G := fun z => ∑ i ∈ A, L i z
  refine ⟨V,hv,hc',v,G,fun n => ContDiff.sum (f := fun i => ψ i n) (fun i hi => hc i hi n),
    (band_curl_scale_uniform (A := A) (ψ := ψ) (u := u)
      fun i hi => (ht i hi).mono (hU' i hi)).congr_right (fun z hz => (h z hz).1.symm),
    memLp_finsetSum _ (fun i hi => (hm i hi).mono_measure
      (Measure.restrict_mono_set _ (hU' i hi))),?_⟩
  let ν := (μ).restrict (I ∩ V)
  have hl (i) (hi : i ∈ A) :
      Tendsto (fun n => eLpNorm (gradient (ψ i n) - L i) 2 ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd i hi)
      (fun _ => zero_le) fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hU' i hi))
  have hs := tendsto_finsetSum A hl
  simp only [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) ?_
  intro n
  have heq : gradient (v n) - G = ∑ i ∈ A, (gradient (ψ i n) - L i) := by
    funext z
    have hu' : ∀ i ∈ A, DifferentiableAt ℝ (ψ i n) z :=
      fun i hi => (hc i hi n).differentiable (by simp) z
    simp only [v,G,gradient,Pi.sub_apply,Finset.sum_apply,fderiv_fun_sum hu',map_sum,
      Finset.sum_sub_distrib]
  dsimp only
  rw [heq]
  exact eLpNorm_sum_le (by norm_num)

end RemovableSingularityLean.Weights
