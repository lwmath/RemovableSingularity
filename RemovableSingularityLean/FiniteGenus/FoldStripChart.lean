/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.FoldField
public import RemovableSingularityLean.FiniteGenus.FieldCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

/-!
# Lifting the parameter field near a strip zero

§3. On a regular edge arc the common tangent kernel is
spanned by the velocity. The inverse speed in the parameter field
therefore recovers the horizontal component of the folded field
throughout a neighborhood of the middle of the strip.
-/

public section

open Set Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {S : Set E3} {g u : E3 → ℝ} {ε c s : ℝ} {γ : ℝ → E3}

local notation "Y" => (Set.ofPred fun x : E3 => x ∈ S ∧ g x = 0)

private theorem strip_horizontal {L M : E3 →L[ℝ] ℝ} {n v Z : E3}
    (ht : Function.Surjective (L.prod M)) (hv : v ≠ 0)
    (hl : L v = 0) (hm : M v = 0) (ho : ⟪n, v⟫ = 0)
    (hw : L (collarSplit n Z).1 = 0) (hw' : M (collarSplit n Z).1 = 0) :
    (‖v‖⁻¹ * ⟪Z, normalize v⟫) • v = (collarSplit n Z).1 := by
  let A := (L.prod M).toLinearMap
  have hr : Module.finrank ℝ (LinearMap.ker A) = 1 := by
    have h := A.finrank_range_add_finrank_ker
    have hd : Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × ℝ) + 1 := by
      simp [E3, Module.finrank_prod]
    rw [LinearMap.range_eq_top.mpr ht, finrank_top, hd] at h
    exact Nat.add_left_cancel h
  have hv' : normalize v ∈ LinearMap.ker A := by
    have h : v ∈ LinearMap.ker A := show A v = 0 from Prod.ext hl hm
    exact (LinearMap.ker A).smul_mem _ h
  have hz : (collarSplit n Z).1 ∈ LinearMap.ker A := show A _ = 0 from Prod.ext hw hw'
  have hu := norm_normalize hv
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hr hv' (norm_ne_zero_iff.mp
    (hu.trans_ne one_ne_zero))] at hz
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hz
  have ho' : ⟪n, normalize v⟫ = 0 := by
    rw [NormedSpace.normalize, real_inner_smul_right, ho, mul_zero]
  have he := congrArg (fun w : E3 => ⟪w, normalize v⟫) hb
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    collarSplit, inner_sub_left, ho', mul_zero, sub_zero] at he
  rw [← he, mul_comm, ← smul_smul]
  exact hb

private theorem strip_chart_deriv {p : ℝ × ℝ} (hd : DifferentiableAt ℝ γ p.1)
    (w : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (γ q.1, q.2)) p w = (w.1 • deriv γ p.1, w.2) := by
  have h := (hd.hasFDerivAt.comp p (f := Prod.fst) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  erw [h.fderiv]
  exact Prod.ext (fderiv_eq_smul_deriv (f := γ) (x := p.1) w.1) rfl

private theorem strip_coordinates (hs : embedded_surface S)
    (hn : surfaceProjection hs (γ s) (gradient g (γ s)) ≠ 0)
    (hg : ContDiffAt ℝ 1 g (γ s)) (hd : DifferentiableAt ℝ γ s)
    (hv : deriv γ s ≠ 0) (hy : ∀ᶠ r in 𝓝 s, γ r ∈ Y) (ε a : ℝ) (u : E3 → ℝ) :
    let X := cutField hs u ε
    let η := outerNormal hs g
    let P := collarInParameter X η γ (s, a)
    (P.1 • deriv γ s, P.2) = collarSplit (η (γ s)) (collarVector X η (γ s, a)) := by
  intro X η P
  have hx := hy.self_of_nhds.1
  obtain ⟨f, hf⟩ := hs (γ s) hx
  obtain ⟨_, hL, hM, ho⟩ := outerNormal_outward hs hx hf hn
  have ht := transverse_coordinates (strict_surface_equation hf).2 hL hM.ne'
  have hf₀ : f ∘ γ =ᶠ[𝓝 s] fun _ => 0 :=
    (hy.and (hd.continuousAt.eventually hf.2.2)).mono fun _ h => h.2.mp h.1.1
  have hg₀ : g ∘ γ =ᶠ[𝓝 s] fun _ => 0 := hy.mono fun _ hr => hr.2
  have hl := ((strict_surface_equation hf).1.hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hf₀)
  have hm := ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hg₀)
  have hZ : fderiv ℝ f (γ s) (collarVector X η (γ s, a)) = 0 := by
    simp only [collarVector, NormedSpace.normalize, X, η, map_add, map_smul,
      cutField_tangent hs hx hf, hL, smul_zero, add_zero]
  obtain ⟨hw, hw', _⟩ := collarSplit_tangent hs hx hf hn hZ
  exact Prod.ext (strip_horizontal ht hv hl hm (ho _ hl hm) hw hw') (real_inner_comm _ _)

/-- The parameter field pushes forward to the actual folded field
on an open neighborhood of the retained arc at height one half. -/
theorem foldedField_strip_chart (hs : embedded_surface S)
    (hn : ∀ x ∈ Y, surfaceProjection hs x (gradient g x) ≠ 0)
    (hcut : ∀ x ∈ Y, c < ‖cutField hs u ε x‖)
    (hg : ∀ x ∈ Y, ContDiffAt ℝ 1 g x)
    (hγ : ContDiffAt ℝ 2 γ s) (hv : deriv γ s ≠ 0) (hy : ∀ᶠ r in 𝓝 s, γ r ∈ Y) :
    let θ := fun p : ℝ × ℝ => (γ p.1, p.2)
    let P := collarInParameter (cutField hs u ε) (outerNormal hs g) γ
    ∀ᶠ p in 𝓝 (s, (1 : ℝ) / 2), θ p ∈ foldedCut S g ∧
      fderiv ℝ θ p (P p) = foldedField hs g u ε c (θ p) := by
  intro θ P
  have hc : ContDiffAt ℝ 1 (deriv γ) s := hγ.derivWithin (by norm_num)
  have ht : Tendsto Prod.fst (𝓝 (s, (1 : ℝ) / 2)) (𝓝 s) := continuousAt_fst
  have ha : Tendsto Prod.snd (𝓝 (s, (1 : ℝ) / 2)) (𝓝 (1 / 2)) := continuousAt_snd
  filter_upwards [ht.eventually hy.eventually_nhds, ht.eventually (hc.continuousAt.eventually_ne hv),
    ht.eventually (hγ.eventually (by norm_num)), ha (Icc_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1))] with p hp hv' hc' ha'
  have hy' := hp.self_of_nhds
  have hi : p.2 ∈ Icc (0 : ℝ) 1 := ha'
  have hz : θ p ∈ foldedCut S g := by
    refine ⟨hy'.1, ?_, hi.2⟩
    change g (γ p.1) + min p.2 0 ^ 2 = 0
    rw [min_eq_right hi.1, hy'.2, sq, zero_mul, zero_add]
  refine ⟨hz, ?_⟩
  have hd := hc'.differentiableAt (by norm_num)
  rw [foldedField_strip hz hn hcut hi.1]
  unfold θ
  rw [strip_chart_deriv hd, gluedField_strip _ (hcut _ hy').le]
  exact strip_coordinates hs (hn _ hy') (hg _ hy') hd hv' hp ε p.2 u

end RemovableSingularityLean.FiniteGenus