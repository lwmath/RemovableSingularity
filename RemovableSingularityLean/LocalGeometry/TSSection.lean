/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lifting the inclusion of two overlapping star-shaped regions

§2. Choose the same lift at a point of the intersection.
Contractibility gives lifts on the two regions, and uniqueness on
the connected overlap makes them a single continuous section.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff


variable {U V W : Set E3} {a b : E3} {T : Type*} [TopologicalSpace T] {p : T → U}

/-- A lift on an open star-shaped region with a prescribed value.
The extension off the region has no continuity requirement. -/
private theorem ts_star_lift (hp : IsCoveringMap p)
    (ho : IsOpen V) (hs : StarConvex ℝ a V) (hv : V ⊆ U)
    {z : E3} (hz : z ∈ V) {t : T} (ht : (p t).val = z) :
    ∃ g : E3 → T, ContinuousOn g V ∧ (∀ x ∈ V, (p (g x)).val = x) ∧ g z = t := by
  classical
  let : ContractibleSpace V := hs.contractibleSpace ⟨z,hz⟩
  let : LocallyPathConnectedSpace V := ho.locallyPathConnectedSpace
  let f : C(V,U) := ⟨fun x => ⟨x.val, hv x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  obtain ⟨G, ⟨hG, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    f ⟨z,hz⟩ t (Subtype.ext ht)
  let g : E3 → T := fun x => if h : x ∈ V then G ⟨x,h⟩ else t
  have he (x) (hx : x ∈ V) : g x = G ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨g, ?_, ?_, (he z hz).trans hG⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr fun x => (he x.val x.property).symm
  · intro x hx
    rw [he x hx]
    exact congrArg Subtype.val (congrFun hg ⟨x,hx⟩)

/-- Trivialize one sheet of a covering by lifting on an open cover.
No assumption on the topology or number of sheets of the total space. -/
theorem ts_section (hp : IsCoveringMap p) (honto : Function.Surjective p)
    (ho : IsOpen V) (ho' : IsOpen W) (hs : StarConvex ℝ a V) (hs' : StarConvex ℝ b W)
    (hc : IsConnected (V ∩ W)) (hu : V ∪ W = U) :
    ∃ s : U → T, Continuous s ∧ ∀ x, p (s x) = x := by
  classical
  have hv : V ⊆ U := hu ▸ subset_union_left
  have hw : W ⊆ U := hu ▸ subset_union_right
  obtain ⟨z, hz⟩ := hc.nonempty
  obtain ⟨t, ht⟩ := honto ⟨z,hv hz.1⟩
  have ht' : (p t).val = z := congrArg Subtype.val ht
  obtain ⟨v,hv',hpv,hvz⟩ := ts_star_lift hp ho hs hv hz.1 ht'
  obtain ⟨w,hw',hpw,hwz⟩ := ts_star_lift hp ho' hs' hw hz.2 ht'
  have he : EqOn v w (V ∩ W) := hp.eqOn_of_comp_eqOn hc.isPreconnected
    (hv'.mono inter_subset_left) (hw'.mono inter_subset_right)
    (fun x hx => Subtype.ext ((hpv x hx.1).trans (hpw x hx.2).symm))
    hz (hvz.trans hwz.symm)
  let g := V.piecewise v w
  have hvg : EqOn g v V := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hwg : EqOn g w W := by
    intro x hx
    by_cases h : x ∈ V
    · exact (hvg h).trans (he ⟨h,hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  have hg : ContinuousOn g U := by
    rw [← hu]
    exact (hv'.congr hvg).union_of_isOpen (hw'.congr hwg) ho ho'
  refine ⟨U.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg, ?_⟩
  rintro ⟨x,hx⟩
  apply Subtype.ext
  change (p (g x)).val = x
  rw [← hu] at hx
  rcases hx with h|h
  · rw [hvg h, hpv _ h]
  · rw [hwg h, hpw _ h]

end RemovableSingularityLean.LocalGeometry
