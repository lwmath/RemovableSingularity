/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapEuler
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# First variation of a normal graph in coordinates

§2. Work with the energy difference on a compact set,
so finiteness of the entire sheet energy is unnecessary. The position
parameter on the base stays fixed while differentiating in height.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {L : ∀ x, ℝ × T x → ℝ}
  {w : ∀ x, ℝ × T x} {ψ : E → ℝ} {s k : Set E}

/-- The test jet vanishes away from the image of the relative support. -/
theorem gapTestJet_support (hs : IsOpen s) (hc : HasCompactSupport (s.domRestrict ψ))
    (R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x) :
    ∃ k : Set E, IsCompact k ∧ k ⊆ s ∧ ∀ x ∈ s \ k, gapTestJet R ψ x = 0 := by
  let k := Subtype.val '' tsupport (s.domRestrict ψ)
  have hk : IsCompact k := hc.isCompact.image continuous_subtype_val
  refine ⟨k, hk, fun _ ⟨y, _, he⟩ => he ▸ y.property, ?_⟩
  intro x hx
  have he : ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(hs.sdiff hk.isClosed).mem_nhds hx] with y hy
    by_contra h
    exact hy.2 ⟨⟨y, hy.1⟩, subset_closure (show (⟨y, hy.1⟩ : s) ∈
      Function.support (s.domRestrict ψ) from h), rfl⟩
  have hd : HasFDerivAt ψ (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq he
  rw [gapTestJet, hd.fderiv, map_zero, he.eq_of_nhds]
  rfl

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {δ : ℝ}

/-- Integrate the first variation and move back to the full open set.
The scalar continuity hypotheses are on a compact family of variations,
so no topology on the collection of tangent frames is needed. -/
theorem gap_hasDerivAt_integral
    (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s) (hμ : μ k ≠ ⊤)
    (hsupp : ∀ x ∈ s \ k, gapTestJet R ψ x = 0)
    (hδ : 0 < δ)
    (hd : ∀ x ∈ k, ∀ t ∈ Icc (-δ) δ,
      DifferentiableAt ℝ (L x) (w x + t • gapTestJet R ψ x))
    (hval : ∀ t ∈ Icc (-δ) δ,
      ContinuousOn (fun x => L x (w x + t • gapTestJet R ψ x) - L x (w x)) k)
    (hder : ContinuousOn (fun p : ℝ × E =>
      fderiv ℝ (L p.2) (w p.2 + p.1 • gapTestJet R ψ p.2) (gapTestJet R ψ p.2))
      (Icc (-δ) δ ×ˢ k)) :
    IntegrableOn (gapEulerIntegrand R L w ψ) s μ ∧
    HasDerivAt (fun t : ℝ => ∫ x in k, L x (w x + t • gapTestJet R ψ x) - L x (w x) ∂μ)
      (∫ x in s, gapEulerIntegrand R L w ψ x ∂μ) 0 := by
  let F (t : ℝ) (x : E) := L x (w x + t • gapTestJet R ψ x) - L x (w x)
  let D (t : ℝ) (x : E) :=
    fderiv ℝ (L x) (w x + t • gapTestJet R ψ x) (gapTestJet R ψ x)
  have hI : Icc (-δ) δ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_neg_of_pos hδ) hδ
  have hzero : F 0 = fun _ => 0 := by funext x; simp [F]
  have hD : ContinuousOn (D 0) k :=
    hder.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨mem_of_mem_nhds hI, hx⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hder
  have hF (x : E) (hx : x ∈ k) (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      HasDerivAt (fun t => F t x) (D t x) t := by
    have hu : HasDerivAt (fun r : ℝ => w x + r • gapTestJet R ψ x) (gapTestJet R ψ x) t := by
      simpa only [one_smul] using
        (((hasDerivAt_id' t).smul_const (gapTestJet R ψ x)).const_add (w x))
    exact (((hd x hx t ht).hasFDerivAt.comp_hasDerivAt t hu).sub_const (L x (w x)))
  obtain ⟨hi, hv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict k) (F := F) (F' := D) (bound := fun _ => C) hI
    (by filter_upwards [hI] with t ht using (hval t ht).aestronglyMeasurable hk.measurableSet)
    (by rw [hzero]; exact integrable_zero _ _ _)
    (hD.aestronglyMeasurable hk.measurableSet)
    (by filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using
          fun t ht => hC (t, x) ⟨ht, hx⟩)
    (integrableOn_const hμ)
    (by filter_upwards [ae_restrict_mem hk.measurableSet] with x hx using hF x hx)
  have h0 : D 0 = gapEulerIntegrand R L w ψ := by funext x; simp [D, gapEulerIntegrand]
  rw [h0] at hi hv
  have hz (x : E) (hx : x ∈ s \ k) : gapEulerIntegrand R L w ψ x = 0 := by
    rw [gapEulerIntegrand, hsupp x hx, map_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs.measurableSet hks hz]
  exact ⟨IntegrableOn.of_forall_sdiff_eq_zero hi hs.measurableSet hz, hv⟩

end RemovableSingularityLean.LocalGeometry
