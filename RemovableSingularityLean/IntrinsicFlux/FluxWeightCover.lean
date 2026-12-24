/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxWeightOverlap
import RemovableSingularityLean.IntrinsicFlux.FluxWeightSelect
import RemovableSingularityLean.IntrinsicFlux.FluxWeightSum
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import RemovableSingularityLean.IntrinsicFlux.FluxTurnCurvature
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Choose

/-!
# Summing moving curvature estimates on the support

§5. Compactness gives a minimum radius for the finite
selection. Only the universal overlap count enters the estimate.
The smaller balls need no disjointness or area assumption.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "D" => intrinsicEDist


theorem flux_weight_cover :
    ∃ N : ℕ, ∀ {S V K P J : Set E3} {H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}
      {W Z : E3 → ℝ≥0∞} {C : ℝ≥0∞},
    embedded_surface S → FluxTurnSelection S V K H d k P A T →
    IsCompact J → J ⊆ S ∩ V → AEMeasurable W ((μ).restrict S) →
    let r := fun p => fluxRadius S P d k p / 1048576
    (∀ p ∈ J, ∃ Y : Set E3, MeasurableSet Y ∧ Y ⊆ S ∧
      (∀ x ∈ Y, D S p x ≤ E (64 * r p)) ∧
      (∫⁻ y in {y ∈ J | D S p y < E (3 * r p)}, Z y ∂μ) ≤ C * ∫⁻ y in Y, W y ∂μ) →
    (∫⁻ y in J, Z y ∂μ) ≤ C * (N * ∫⁻ y in S, W y ∂μ) := by
  classical
  obtain ⟨N,hN⟩ := flux_weight_overlap
  refine ⟨N,?_⟩
  intro S V K P J H d k A T W Z C hs hsel hc hj hm r hlocal
  rcases J.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  have hpos := (flux_turn_curvature hs hsel).2.1
  have hn := hN hs hsel
  obtain ⟨_,_,_,_,_,_,_,hlip,_⟩ := hsel
  let s := fluxRadius S P d k
  have hsub : J ⊆ S := hj.trans inter_subset_left
  have hcont : ContinuousOn s J := by
    intro x hx
    have h := (mass_distance_continuous hs x x (hsub hx)).mono hsub
    refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
    have he : D S x x < ε := (intrinsicEDist_self (hsub hx)).trans_lt hε
    filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds he)] with z hz hd
    rw [edist_comm]
    exact (hlip x (hj hx) z (hj hz)).trans_lt hd
  obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn hne hcont
  obtain ⟨F,hF,hsep,hcov⟩ := flux_weight_select (s := s) hs hc hsub
    (hpos _ (hj hq)).1 (fun _ hx => hmin hx) (fun _ hx _ hy => hlip _ (hj hx) _ (hj hy))
  choose! Y hY using hlocal
  have hover (x) (Q : Finset E3) (hQ : Q ⊆ F) (hy : ∀ p ∈ Q, x ∈ Y p) : Q.card ≤ N :=
    hn Q x (fun _ hp => hj (hF (hQ hp)))
      (fun p hp z hz => hsep p (hQ hp) z (hQ hz))
      (fun p hp => (hY p (hF (hQ hp))).2.2.1 _ (hy p hp))
  have hsum := flux_weight_sum hm (fun p hp => And.intro (hY p (hF hp)).1
    (hY p (hF hp)).2.1) hover
  let B := fun p => {y ∈ J | D S p y < E (3 * r p)}
  have hB : J ⊆ ⋃ p ∈ F, B p := by
    intro y hy
    obtain ⟨p,hp,hd⟩ := hcov y hy
    exact mem_iUnion₂.mpr ⟨p,hp,hy,hd⟩
  have hu (G : Finset E3) : (∫⁻ y in ⋃ p ∈ G, B p, Z y ∂μ) ≤
      ∑ p ∈ G, ∫⁻ y in B p, Z y ∂μ := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert p G hp ih =>
      rw [Finset.set_biUnion_insert,Finset.sum_insert hp]
      exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
  refine (lintegral_mono' (Measure.restrict_mono hB le_rfl) (le_refl Z)).trans
    ((hu F).trans (le_trans ?_ (mul_le_mul_right hsum C)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => (hY p (hF hp)).2.2.2

end RemovableSingularityLean.IntrinsicFlux
