/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Exceptional directions of the tangency maps

§3. On the zero-height subset, projecting out the parameter
derivative gives a singular derivative *within the subset*. This applies
the equal-dimensional Sard theorem directly, without choosing local inverse
branches or taking a second derivative of the height.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace RemovableSingularityLean.FiniteGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem singular_on_zero_set {F : E → E} {h : E → ℝ} {s : Set E} {x : E}
    (hx : x ∈ s) (hz : ∀ z ∈ s, h z = 0)
    (hF : DifferentiableAt ℝ F x) {L : E →L[ℝ] ℝ} (hL : L ≠ 0)
    (hh : HasFDerivAt h (L.comp (fderiv ℝ F x)) x) :
    ∃ D : E →L[ℝ] E, HasFDerivWithinAt F D s x ∧ D.det = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, L v = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, L w ≠ 0 := by
      exact not_forall.mp (fun h => hL (ContinuousLinearMap.ext h))
    exact ⟨(L w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  let D := fderiv ℝ F x - (L.comp (fderiv ℝ F x)).smulRight v
  have heq : EqOn F (F - fun z => h z • v) s := by
    intro z hzs
    simp [hz z hzs]
  refine ⟨D, (hF.hasFDerivAt.sub (hh.smul_const v)).hasFDerivWithinAt.congr heq (heq hx), ?_⟩
  by_contra hdet
  have hsurj : Function.Surjective D := (D.toContinuousLinearEquivOfDetNeZero hdet).surjective
  obtain ⟨w, hw⟩ := hsurj v
  have hzero : L (D w) = 0 := by
    simp [D, map_sub, hv]
  rw [hw, hv] at hzero
  exact one_ne_zero hzero

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- At a zero of the height the derivative along the tangency graph is
the parameter covector composed with the derivative of the direction map.
A nonzero covector suffices to discard all these directions. -/
theorem zero_height_image_null {F : E → E} {h : E → ℝ} {s : Set E}
    (hF : ∀ x ∈ s, DifferentiableAt ℝ F x)
    (hh : ∀ x ∈ s, h x = 0 → ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧
      HasFDerivAt h (L.comp (fderiv ℝ F x)) x) :
    μ (F '' {x ∈ s | h x = 0}) = 0 := by
  have hsing (x : E) (hx : x ∈ {x ∈ s | h x = 0}) :
      ∃ D : E →L[ℝ] E, HasFDerivWithinAt F D {z ∈ s | h z = 0} x ∧ D.det = 0 := by
    obtain ⟨L, hL, hd⟩ := hh x hx.1 hx.2
    exact singular_on_zero_set (h := h) hx (fun _ hz => hz.2) (hF x hx.1) hL hd
  choose! D hd hz using hsing
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hd hz

/-- For almost every direction all preimages are regular and have nonzero
height. Take the countable index to include both normal signs. In a source
chart, u i (x,y) is the leaf height at x in direction y, and F i x is the
direction of tangency. Only first derivatives at zero height enter. -/
theorem ae_regular_nonzero_height {ι : Type*} [Countable ι]
    {s : ι → Set E} {F : ι → E → E} {u : ι → E × E → ℝ}
    (hF : ∀ i, ∀ x ∈ s i, DifferentiableAt ℝ (F i) x)
    (hu : ∀ i, ∀ x ∈ s i, u i (x, F i x) = 0 →
      ∃ D : E × E →L[ℝ] ℝ, HasFDerivAt (u i) D (x, F i x) ∧
        (∀ v, D (v, 0) = 0) ∧ ∃ w, D (0, w) ≠ 0) :
    ∀ᵐ y ∂μ, ∀ i, ∀ x ∈ s i, F i x = y →
      (fderiv ℝ (F i) x).det ≠ 0 ∧ u i (x, y) ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  have hc : μ (F i '' {x ∈ s i | (fderiv ℝ (F i) x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ (F i))
      (fun x hx => (hF i x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  have hz : μ (F i '' {x ∈ s i | u i (x, F i x) = 0}) = 0 := by
    refine zero_height_image_null μ (h := fun x => u i (x, F i x)) (hF i) ?_
    intro x hx hzero
    obtain ⟨D, hd, ht, w, hw⟩ := hu i x hx hzero
    let L := D.comp (ContinuousLinearMap.inr ℝ E E)
    refine ⟨L, fun h => hw (show L w = 0 by rw [h]; rfl), ?_⟩
    have hg := (hasFDerivAt_id x (𝕜 := ℝ)).prodMk (hF i x hx).hasFDerivAt
    have he : L.comp (fderiv ℝ (F i) x) =
        D.comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (F i) x)) := by
      ext v
      change D (0, fderiv ℝ (F i) x v) = D (v, fderiv ℝ (F i) x v)
      simpa only [ht v, zero_add, Prod.mk_add_mk, add_zero] using
        (map_add D (v, 0) (0, fderiv ℝ (F i) x v)).symm
    rw [he]
    exact hd.comp x hg
  rw [ae_iff]
  apply measure_mono_null _ (measure_union_null hc hz)
  intro y hy
  by_contra havoid
  apply hy
  intro x hx he
  subst y
  exact ⟨fun h => havoid (.inl ⟨x, ⟨hx, h⟩, rfl⟩),
    fun h => havoid (.inr ⟨x, ⟨hx, h⟩, rfl⟩)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem simple_zero_of_regular_projection {s : E → ℝ} {F : E → E}
    {Q : ℝ × E → ℝ} {x : E} (hs : DifferentiableAt ℝ s x) (hF : DifferentiableAt ℝ F x)
    (hreg : (fderiv ℝ F x).det ≠ 0) (hz : ∀ᶠ z in 𝓝 x, Q (s z, F z) = 0)
    {D : ℝ × E →L[ℝ] ℝ} (hd : HasFDerivAt Q D (s x, F x)) (hD : ∃ w, D (0, w) ≠ 0) :
    D (1, 0) ≠ 0 := by
  obtain ⟨w, hw⟩ := hD
  have hsurj : Function.Surjective (fderiv ℝ F x) :=
    ((fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero hreg).surjective
  obtain ⟨v, hv⟩ := hsurj w
  have hg := hs.hasFDerivAt.prodMk hF.hasFDerivAt
  have he : (fun z => Q (s z, F z)) =ᶠ[𝓝 x] fun _ => 0 := hz
  have hzero := (hd.comp x hg).unique
    (he.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) x))
  have hvzero : D (fderiv ℝ s x v, fderiv ℝ F x v) = 0 :=
    DFunLike.congr_fun hzero v
  intro h
  apply hw
  rw [← hv]
  have heq : (fderiv ℝ s x v, fderiv ℝ F x v) =
      fderiv ℝ s x v • ((1, 0) : ℝ × E) + (0, fderiv ℝ F x v) := by simp
  rw [heq, map_add, map_smul, h, smul_zero, zero_add] at hvzero
  exact hvzero

/-- §3. In a chart of the normal circle bundle the pair (s,F)
parametrizes Q = 0. For almost every direction all covered zeros of the
one-variable boundary equation are simple. Only the nonvanishing of the
angular derivative is needed in addition to differentiability. -/
theorem ae_simple_boundary_zeros {ι : Type*} [Countable ι]
    {K : ι → Set E} {s : ι → E → ℝ} {F : ι → E → E} {Q : ι → ℝ × E → ℝ}
    (hs : ∀ i, ∀ x ∈ K i, DifferentiableAt ℝ (s i) x)
    (hF : ∀ i, ∀ x ∈ K i, DifferentiableAt ℝ (F i) x)
    (hz : ∀ i, ∀ x ∈ K i, ∀ᶠ z in 𝓝 x, Q i (s i z, F i z) = 0)
    (hQ : ∀ i, ∀ x ∈ K i, ∃ D : ℝ × E →L[ℝ] ℝ,
      HasFDerivAt (Q i) D (s i x, F i x) ∧ ∃ w, D (0, w) ≠ 0) :
    ∀ᵐ y ∂μ, ∀ i, ∀ x ∈ K i, F i x = y →
      Q i (s i x, y) = 0 ∧ deriv (fun t => Q i (t, y)) (s i x) ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  have hc : μ (F i '' {x ∈ K i | (fderiv ℝ (F i) x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ (F i))
      (fun x hx => (hF i x hx.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  rw [ae_iff]
  apply measure_mono_null _ hc
  intro y hy
  by_contra havoid
  apply hy
  intro x hx he
  subst y
  have hreg : (fderiv ℝ (F i) x).det ≠ 0 := fun h => havoid ⟨x, ⟨hx, h⟩, rfl⟩
  obtain ⟨D, hd, hD⟩ := hQ i x hx
  refine ⟨(hz i x hx).self_of_nhds, ?_⟩
  have hder : HasDerivAt (fun t => Q i (t, F i x)) (D (1, 0)) (s i x) :=
    hd.comp_hasDerivAt _ ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  rw [hder.deriv]
  exact simple_zero_of_regular_projection (hs i x hx) (hF i x hx) hreg (hz i x hx) hd hD

end RemovableSingularityLean.FiniteGenus
