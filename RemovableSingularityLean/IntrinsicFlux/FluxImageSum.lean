/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxImageCenter
public import RemovableSingularityLean.IntrinsicFlux.FluxImageNull
public import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Summation on the full cell images

§5. Distinct centers give disjoint images before the
first tie. The full images can therefore be summed without changing
the comparison constant, since the deleted images are null. The
same sum controls contributions from the inner endpoints.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory
open scoped Function

theorem flux_images_disjoint {S P U B : Set E3} {d k : ℝ} {A : E3 → Q → E3 × E3} {δ : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hPS : P ⊆ S)
    (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hBP : B ⊆ P)
    (hδ : ∀ p ∈ B, 0 < δ p) (hA : ∀ p ∈ B, MassFlowOn S (A p) (Ioo (-δ p) (2*d)))
    (h0 : ∀ p ∈ B, ∀ θ, (A p (0,θ)).1 = p) :
    let s := fluxRadius S P d k
    let J := fun p => fluxParams S P d k p (A p)
    let X := fun p q => (A p q).1
    let M := fun p => X p '' J p
    (∀ p ∈ B, let l := k * R S d p / 20
      ∀ θ ∈ Ioc (-π) π, ∃ T, T < 2*d ∧
        (∀ t ∈ Ico 0 (2*d), s (X p (t,θ)) = l + t ↔ t ≤ T) ∧
        X p (T,θ) ∈ fluxInterface S s ∧
        ∀ t ∈ Ioo 0 T, X p (t,θ) ∉ fluxInterface S s) →
    B.Pairwise (AEDisjoint (surfaceMeasure E3) on M) := by
  intro s J X M hfan
  have he (p) (h : p ∈ B) :=
    flux_image_null (P := P) hs hPS (hBP h) hd hk (hδ p h) (hA p h) (h0 p h)
  intro p hp' q hq' hne
  refine AEDisjoint.congr (Disjoint.aedisjoint ?_) (he p hp').2.2.2 (he q hq').2.2.2
  refine disjoint_left.mpr ?_
  rintro y ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
  have hl : 0 < k * R S d p / 20 :=
    div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS (hBP hp')))) (by norm_num)
  have hcut := (flux_before_cut_iff (P := P) (A := A p) (k := k) (p := p)
    hl (hfan p hp') hu.1).mp hu
  exact hne (flux_image_center hs hp ho hPS hd hk hsep (hBP hp') (hBP hq')
    (hδ p hp') (hδ q hq') (hA p hp') (hA q hq') (h0 p hp') (h0 q hq') hu.1 hv.1 hvu.symm hcut)

theorem flux_image_sum {S P U B : Set E3} {d k : ℝ} {A : E3 → Q → E3 × E3} {δ : E3 → ℝ}
    {f g : E3 → ℝ≥0∞} {C : ℝ≥0∞}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U) (hPS : P ⊆ S)
    (hd : 0 < d) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hB : B.Finite) (hBP : B ⊆ P)
    (hδ : ∀ p ∈ B, 0 < δ p) (hA : ∀ p ∈ B, MassFlowOn S (A p) (Ioo (-δ p) (2*d)))
    (h0 : ∀ p ∈ B, ∀ θ, (A p (0,θ)).1 = p) :
    let s := fluxRadius S P d k
    let J := fun p => fluxParams S P d k p (A p)
    let X := fun p q => (A p q).1
    let M := fun p => X p '' J p
    (∀ p ∈ B, let l := k * R S d p / 20
      ∀ θ ∈ Ioc (-π) π, ∃ T, T < 2*d ∧
        (∀ t ∈ Ico 0 (2*d), s (X p (t,θ)) = l + t ↔ t ≤ T) ∧
        X p (T,θ) ∈ fluxInterface S s ∧
        ∀ t ∈ Ioo 0 T, X p (t,θ) ∉ fluxInterface S s) →
    (∀ p ∈ B, (∫⁻ y in M p, f y ∂surfaceMeasure E3) ≤ C * ∫⁻ y in M p, g y ∂surfaceMeasure E3) →
    (∀ w : E3 → ℝ≥0∞, (∀ p ∈ B, w p ≤ C * ∫⁻ y in M p, g y ∂surfaceMeasure E3) →
      (∑' p : B, w p) ≤ C * ∫⁻ y in S, g y ∂surfaceMeasure E3) ∧
    (∫⁻ y in ⋃ p ∈ B, M p, f y ∂surfaceMeasure E3) ≤
      C * ∫⁻ y in S, g y ∂surfaceMeasure E3 := by
  intro s J X M hfan hcomp
  let μ := surfaceMeasure E3
  have he (p) (h : p ∈ B) :=
    flux_image_null (P := P) hs hPS (hBP h) hd hk (hδ p h) (hA p h) (h0 p h)
  have hm (p) (h : p ∈ B) : NullMeasurableSet (M p) μ := (he p h).1.nullMeasurableSet
  have hi := flux_images_disjoint hs hp ho hPS hd hk hsep hBP hδ hA h0 hfan
  have hsub : (⋃ p ∈ B, M p) ⊆ S := iUnion₂_subset fun p h => (he p h).2.2.1
  have hsum (w : E3 → ℝ≥0∞) (hw : ∀ p ∈ B, w p ≤ C * ∫⁻ y in M p, g y ∂μ) :
      (∑' p : B, w p) ≤ C * ∫⁻ y in S, g y ∂μ := by
    refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set hsub) C)
    rw [lintegral_biUnion₀ hB.countable hm hi,← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun p => hw p p.property
  refine ⟨hsum,?_⟩
  rw [lintegral_biUnion₀ hB.countable hm hi]
  exact hsum (fun p => ∫⁻ y in M p, f y ∂μ) hcomp

end RemovableSingularityLean.IntrinsicFlux
