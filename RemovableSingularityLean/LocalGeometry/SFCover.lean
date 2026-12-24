/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SFPatch
import Mathlib.Topology.LocallyClosed

/-!
# Compact patches over an interior window

§2. Over the closure of a relatively compact interior window,
properness yields a finite cover by compact parametrized pieces. This
also handles manifolds without a global countability assumption.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}
  {S V W : Set N} {φ ψ : N → N}
open MeasureTheory
open scoped ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, Plane)

theorem sf_measurable [MeasurableSpace N] [BorelSpace N] (hs : embedded_surface S) :
    MeasurableSet S := by
  have hl : IsLocallyClosed S := by
    refine isLocallyClosed_iff_isLocallyClosedAt.mpr fun x hx => ?_
    obtain ⟨U,f,k,hU,hxU,hc,hsub,hk,_,hf,_,_⟩ :=
      sf_patch hs isOpen_univ (show x ∈ S ∩ univ from ⟨hx, trivial⟩)
    have hK := hk.image_of_continuousOn (f := f)
      (fun a ha => (hf a ha).continuousAt.continuousWithinAt)
    refine isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
      ⟨_,hK.isClosed,?_⟩
    filter_upwards [hU.eventually_mem hxU] with y hy
    exact ⟨fun h => hc ⟨h,hy⟩,fun h => (hsub h).1⟩
  rw [← coborder_inter_closure (s := S)]
  exact hl.isOpen_coborder.measurableSet.inter isClosed_closure.measurableSet

theorem sf_cover
    (hs : embedded_surface S) (hp : proper_in S V)
    (hc : IsCompact (closure W)) (hw : closure W ⊆ V) :
    ∃ (I : Finset S) (f : S → Plane → N) (k : S → Set Plane),
      S ∩ W ⊆ ⋃ i ∈ I, f i '' k i ∧
      ∀ i, f i '' k i ⊆ S ∧ IsCompact (k i) ∧ InjOn (f i) (k i) ∧
        (∀ a ∈ k i, ContMDiffAt I₂ I₃ 1 (f i) a) ∧
        (∀ a ∈ k i, Function.Injective (mfderiv I₂ I₃ (f i) a)) ∧
        ∀ a ∈ k i, ∀ᶠ u in 𝓝 a, f i u ∈ S := by
  choose U f k ho hx hcov hsub hk hi hf hd hS using
    fun x : S => sf_patch hs isOpen_univ (show x.val ∈ S ∩ univ from ⟨x.property,trivial⟩)
  have hc' : IsCompact (closure S ∩ closure W) := hc.inter_left isClosed_closure
  have hm : closure S ∩ closure W ⊆ S := fun _ h => hp.2 ⟨h.1,hw h.2⟩
  obtain ⟨I,hI⟩ := hc'.elim_finite_subcover U ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,hm h⟩,hx _⟩)
  refine ⟨I,f,k,?_,fun i => ⟨(hsub i).trans inter_subset_left,hk i,hi i,hf i,hd i,hS i⟩⟩
  intro x h
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hI ⟨subset_closure h.1,subset_closure h.2⟩)
  exact mem_iUnion₂.mpr ⟨i,hi,hcov i ⟨h.1,hx⟩⟩

end RemovableSingularityLean.LocalGeometry
