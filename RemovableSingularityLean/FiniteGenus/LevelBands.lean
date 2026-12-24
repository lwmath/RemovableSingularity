/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.EulerEstimate

/-!
# Disjoint level annuli in the punctured window

§3. Use one bicollar of the union of the interior
components. Restrict its first factor to each compact connected curve
and return all images to the punctured window through its inclusion.
-/

public section

open Set Metric Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Band" => Ioo (-1 : ℝ) 1
local notation "mid" => (Subtype.mk 0 (And.intro neg_one_lt_zero zero_lt_one) : Band)

/-- TOP-C1 v2 in the external input register. -/
@[expose] def compact_curve_formula : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℝ X], Nonempty (X ≃ₜ Circle)

/-- BC-S2 v1. A common signed coordinate labels the two sides,
so a one-sided central curve is excluded. -/
@[expose] def signed_bicollar : Prop :=
  ∀ (X : Type) [MetricSpace X] (V C : Set X) (f : X → ℝ),
    IsOpen V → C ⊆ V → IsCompact C →
    (∀ x ∈ C, ∃ b : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ b.source ∧
      ∀ y ∈ b.source, (y ∈ C ↔ (b y).1 = 0) ∧ (b y).1 = f y) →
    ∃ A : C × Band → X, IsOpenEmbedding A ∧ range A ⊆ V ∧ ∀ z : C, A (z, mid) = z.val

theorem interior_level_bands (hcircle : compact_curve_formula) (hcollar : signed_bicollar)
    {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {i : Y → X} (hi : IsOpenEmbedding i)
    {C : Set X} (hC : C ⊆ range i) (hc : IsCompact C) (ht : Nonempty (ChartedSpace ℝ C))
    (f : X → ℝ) (hreg : ∀ x ∈ C, ∃ b : OpenPartialHomeomorph X (ℝ × ℝ), x ∈ b.source ∧
      ∀ y ∈ b.source, (y ∈ C ↔ (b y).1 = 0) ∧ (b y).1 = f y) :
    ∃ (n : ℕ) (e : Fin n → Circle × Band → Y),
      (∀ j, IsOpenEmbedding (e j)) ∧
      Pairwise (fun j k => Disjoint (range (e j)) (range (e k))) ∧
      (∀ j z, i (e j (z, mid)) ∈ C) ∧
      ∀ x ∈ C, ∃ j, range (fun z : Circle => i (e j (z, mid))) = connectedComponentIn C x := by
  classical
  obtain ⟨A, ha, hr, hmid⟩ := hcollar X (range i) C f hi.isOpen_range hC hc hreg
  choose T hT using fun z => hr (mem_range_self (f := A) z)
  have he : i ∘ T = A := funext hT
  have hT' : IsOpenEmbedding T := hi.of_comp T (he.symm ▸ ha)
  let : ChartedSpace ℝ C := ht.some
  have : LocallyConnectedSpace C := ChartedSpace.locallyConnectedSpace ℝ C
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let J := ConnectedComponents C
  let _ := Fintype.ofFinite J
  let σ := (Fintype.equivFin J).symm
  have hex (j : J) : ∃ g : Circle → C, IsOpenEmbedding g ∧
      range g = (ConnectedComponents.mk : C → J) ⁻¹' {j} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe j
    rw [connectedComponents_preimage_singleton]
    let P := connectedComponent x
    have ho : IsOpenEmbedding (Subtype.val : P → C) := isOpen_connectedComponent.isOpenEmbedding_subtypeVal
    have : CompactSpace P := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
    have : ConnectedSpace P := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    let : ChartedSpace C P := ho.singletonChartedSpace
    let : ChartedSpace ℝ P := ChartedSpace.comp ℝ C P
    obtain ⟨b⟩ := hcircle P
    refine ⟨Subtype.val ∘ b.symm, ho.comp b.symm.isOpenEmbedding, ?_⟩
    rw [range_comp, b.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  choose g hgo hgr using hex
  let e (j : Fin (Fintype.card J)) := T ∘ Prod.map (g (σ j)) (id : Band → Band)
  have hm (j z) : i (e j (z, mid)) = (g (σ j) z).val :=
    (hT _).trans (hmid _)
  have hj (j : J) (z : Circle) : ConnectedComponents.mk (g j z) = j := by
    have h := mem_range_self (f := g j) z
    rw [hgr] at h
    exact h
  refine ⟨_, e, fun j => hT'.comp ((hgo _).prodMap (.id)), ?_, fun j z => hm j z ▸
    (g (σ j) z).property, ?_⟩
  · intro j k hjk
    apply disjoint_left.mpr
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have h : g (σ k) w.1 = g (σ j) z.1 := congrArg Prod.fst (hT'.injective hw)
    exact hjk (σ.injective ((hj _ z.1).symm.trans
      ((congrArg ConnectedComponents.mk h.symm).trans (hj _ w.1))))
  · intro x hx
    let y : C := ⟨x, hx⟩
    obtain ⟨j, heq⟩ := σ.surjective (ConnectedComponents.mk y)
    refine ⟨j, ?_⟩
    have h : (fun z : Circle => i (e j (z, mid))) = Subtype.val ∘ g (σ j) := funext (hm j)
    rw [h, range_comp, hgr, heq, connectedComponents_preimage_singleton,
      connectedComponentIn_eq_image hx]

end RemovableSingularityLean.FiniteGenus
