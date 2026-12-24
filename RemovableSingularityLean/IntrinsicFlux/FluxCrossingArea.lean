/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.AreaFormula
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Counting crossings with a weight on the source

§5. Different labels at one height can carry different jump
weights. For an indicator, count preimages in the indicated part
of the source. Monotone convergence on each fiber and on the line
then gives the formula for a nonnegative measurable weight.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set MeasureTheory FiniteGenus
open scoped ENNReal

local notation "E" => ENNReal.ofReal

private theorem flux_crossing_indicator {S B : Set ℝ} (f : ℝ → ℝ) (hB : MeasurableSet B)
    (c : ℝ≥0∞) (y : ℝ) :
    (∫⁻ x : {x // x ∈ S ∧ f x = y}, B.indicator (fun _ => c) x.val ∂Measure.count) =
      Measure.count ((B ∩ S) ∩ f ⁻¹' {y}) * c := by
  let i : {x // x ∈ S ∧ f x = y} → ℝ := Subtype.val
  have he : i '' (i ⁻¹' B) = (B ∩ S) ∩ f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨hz,z.property.1⟩,z.property.2⟩
    · rintro ⟨⟨hb,hs⟩,hy⟩
      exact ⟨⟨x,hs,hy⟩,hb,rfl⟩
  rw [← he,Measure.count_injective_image (show Function.Injective i from Subtype.val_injective),
    mul_comm]
  exact lintegral_indicator_const_comp (f := i) measurable_subtype_coe hB c

theorem flux_crossing_area {S : Set ℝ} {f : ℝ → ℝ} {w : ℝ → ℝ≥0∞}
    (hS : MeasurableSet S) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hw : Measurable w) :
    let N := fun y => ∑' x : {x // x ∈ S ∧ f x = y}, w x
    AEMeasurable N volume ∧ (∫⁻ y, N y) = ∫⁻ x in S, w x * E |deriv f x| := by
  let j := fun x => E |deriv f x|
  have hj : Measurable j := (continuous_abs.measurable.comp (measurable_deriv f)).ennreal_ofReal
  let F := fun (u : ℝ → ℝ≥0∞) y =>
    ∫⁻ x : {x // x ∈ S ∧ f x = y}, u x ∂Measure.count
  have he : (fun y => ∑' x : {x // x ∈ S ∧ f x = y}, w x) = F w :=
    funext fun _ => (lintegral_count _).symm
  dsimp only
  rw [he]
  refine Measurable.ennreal_induction (motive := fun u =>
    AEMeasurable (F u) volume ∧ (∫⁻ y, F u y) = ∫⁻ x in S, u x * j x) ?_ ?_ ?_ hw
  · intro c B hB
    obtain ⟨hm,ha⟩ := area_formula_count volume (hB.inter hS)
      (fun x hx => hf x hx.2) (w := fun _ => c) measurable_const
    have hc : F (B.indicator fun _ => c) =
        fun y => Measure.count ((B ∩ S) ∩ f ⁻¹' {y}) * c :=
      funext (flux_crossing_indicator f hB c)
    rw [hc]
    refine ⟨hm,ha.symm.trans ?_⟩
    simp_rw [← indicator_mul_left B (fun _ => c) j]
    rw [setLIntegral_indicator hB]
    exact lintegral_congr fun x => by
      rw [← toSpanSingleton_deriv,ContinuousLinearMap.det_toSpanSingleton,mul_comm]
  · intro u v _ hu _ iu iv
    have hadd : F (u + v) = fun y => F u y + F v y := by
      funext y
      exact lintegral_add_left (hu.comp measurable_subtype_coe) _
    rw [hadd]
    refine ⟨iu.1.add iv.1,?_⟩
    simp only [Pi.add_apply,add_mul]
    rw [lintegral_add_left' iu.1,iu.2,iv.2,lintegral_add_left (hu.fun_mul hj)]
  intro u hu hmono ih
  have hsup : F (fun x => ⨆ n, u n x) = fun y => ⨆ n, F (u n) y := by
    funext y
    exact lintegral_iSup (f := fun n (x : {x // x ∈ S ∧ f x = y}) => u n x)
      (fun n => (hu n).comp measurable_subtype_coe) (fun _ _ h x => hmono h x)
  rw [hsup]
  refine ⟨AEMeasurable.iSup fun n => (ih n).1,?_⟩
  have hinc (y) : Monotone fun n => F (u n) y :=
    fun _ _ h => lintegral_mono fun x => hmono h x
  simp only [ENNReal.iSup_mul]
  rw [lintegral_iSup' (fun n => (ih n).1) (Filter.Eventually.of_forall hinc),
    lintegral_iSup (fun n => (hu n).fun_mul hj) (fun _ _ h x => mul_le_mul_left (hmono h x) _)]
  exact iSup_congr fun n => (ih n).2

end RemovableSingularityLean.IntrinsicFlux
