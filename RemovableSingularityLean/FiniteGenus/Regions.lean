/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Compact

/-!
# Components on the two sides of a regular cut

§3. X is the compact surface piece with the puncture adjoined.
Local connectedness is used only away from p, including at the outer boundary.
-/

public section

open Set Filter
open scoped Topology

namespace RemovableSingularityLean.FiniteGenus

variable {X : Type*} [TopologicalSpace X] {Ω : Set X} {x : X}

private theorem component_relatively_closed (hx : x ∈ Ω) :
    closure (connectedComponentIn Ω x) ∩ Ω ⊆ connectedComponentIn Ω x := by
  let V := connectedComponentIn Ω x
  have hsub : V ⊆ closure V ∩ Ω := subset_inter subset_closure (connectedComponentIn_subset _ _)
  have hc : IsPreconnected (closure V ∩ Ω) :=
    isPreconnected_connectedComponentIn.subset_closure hsub inter_subset_left
  exact hc.subset_connectedComponentIn (hsub (mem_connectedComponentIn hx)) inter_subset_right

variable [T1Space X] {p : X} [LocallyConnectedSpace ({p}ᶜ : Set X)]

private theorem component_open_away (ho : IsOpen Ω) (hp : p ∉ Ω) :
    IsOpen (connectedComponentIn Ω x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hzΩ := connectedComponentIn_subset Ω x hz
  let S := ({p}ᶜ : Set X)
  let z' : S := ⟨z, fun he => hp (mem_singleton_iff.mp he ▸ hzΩ)⟩
  let A := (Subtype.val : S → X) ⁻¹' Ω
  have ha : IsOpen A := ho.preimage continuous_subtype_val
  obtain ⟨V, hv, hvo, hzv, hvc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstance : LocallyConnectedSpace S) z' A (ha.mem_nhds hzΩ)
  let W := (Subtype.val : S → X) '' V
  have hw : IsOpen W := (show IsOpen S from isOpen_compl_singleton).isOpenMap_subtype_val _ hvo
  have hzw : z ∈ W := ⟨z', hzv, rfl⟩
  have hwc : IsPreconnected W := hvc.isPreconnected.image _ continuous_subtype_val.continuousOn
  rw [connectedComponentIn_eq hz]
  exact mem_of_superset (hw.mem_nhds hzw)
    (hwc.subset_connectedComponentIn hzw (image_subset_iff.mpr hv))

variable [CompactSpace X] {u : X → ℝ} {Γ : Set X} {t : ℝ}

/-- The lower comparison at the puncture excludes a component missing Γ
whose only other boundary values are t. A component not approaching the
puncture is ruled out by an ordinary interior extremum. -/
theorem region_meets_boundary (hu : Continuous u) (ht : 0 < t)
    (hmax : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMax u z)
    (hmin : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMin u z)
    (hslide : ∀ V : Set X, IsOpen V → p ∉ V → Disjoint V Γ → p ∈ closure V →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier V, z ≠ p ∧ u z < a)
    (hx : x ∈ {z | z ≠ p ∧ u z ≠ t}) :
    (connectedComponentIn {z | z ≠ p ∧ u z ≠ t} x ∩ Γ).Nonempty := by
  let R := {z | z ≠ p ∧ u z ≠ t}
  let V := connectedComponentIn R x
  have hr : IsOpen R := isOpen_compl_singleton.inter
    (isOpen_compl_singleton.preimage hu)
  have hpr : p ∉ R := fun h => h.1 rfl
  have ho : IsOpen V := component_open_away hr hpr
  have hsub : V ⊆ R := connectedComponentIn_subset R x
  have hxv : x ∈ V := mem_connectedComponentIn hx
  have hcl : closure V ∩ R ⊆ V := component_relatively_closed hx
  by_contra hmiss
  have hd : Disjoint V Γ := disjoint_left.mpr fun _ hz hγ => hmiss ⟨_, hz, hγ⟩
  have hp : p ∉ closure V := by
    intro hpv
    obtain ⟨z, hz, hzp, hzt⟩ := hslide V ho (fun h => hpr (hsub h)) hd hpv t ht
    rw [frontier, ho.interior_eq] at hz
    exact hz.2 (hcl ⟨hz.1, hzp, hzt.ne⟩)
  have hc : IsCompact (closure V) := isClosed_closure.isCompact
  have hxcl := subset_closure hxv
  rcases lt_or_gt_of_ne hx.2 with hlt | hgt
  · obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn ⟨x, hxcl⟩ hu.continuousOn
    have hzp : z ≠ p := fun h => hp (h ▸ hz)
    have hzv := hcl ⟨hz, hzp, ((hm hxcl).trans_lt hlt).ne⟩
    exact hmin z hzp (disjoint_left.mp hd hzv)
      (hm.isLocalMin (mem_of_superset (ho.mem_nhds hzv) subset_closure))
  · obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn ⟨x, hxcl⟩ hu.continuousOn
    have hzp : z ≠ p := fun h => hp (h ▸ hz)
    have hzv := hcl ⟨hz, hzp, (hgt.trans_le (hm hxcl)).ne'⟩
    exact hmax z hzp (disjoint_left.mp hd hzv)
      (hm.isLocalMax (mem_of_superset (ho.mem_nhds hzv) subset_closure))

/-- Each region contains a boundary extremum. Maximize or minimize on the
closure of its intersection with Γ, according to which side of t occurs.
No choice of parametrization or ordering of the boundary circles is needed. -/
theorem region_contains_critical (hu : Continuous u) (ht : 0 < t)
    (hmax : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMax u z)
    (hmin : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMin u z)
    (hslide : ∀ V : Set X, IsOpen V → p ∉ V → Disjoint V Γ → p ∈ closure V →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier V, z ≠ p ∧ u z < a)
    (hΓ : IsClosed Γ) (hp : p ∉ Γ)
    (hx : x ∈ {z | z ≠ p ∧ u z ≠ t}) :
    ∃ z ∈ connectedComponentIn {z | z ≠ p ∧ u z ≠ t} x, z ∈ Γ ∧
      (IsLocalMaxOn u Γ z ∨ IsLocalMinOn u Γ z) := by
  let R := {z | z ≠ p ∧ u z ≠ t}
  let V := connectedComponentIn R x
  have hr : IsOpen R := isOpen_compl_singleton.inter
    (isOpen_compl_singleton.preimage hu)
  have ho : IsOpen V := component_open_away hr (fun h => h.1 rfl)
  obtain ⟨y, hy, hγ⟩ := region_meets_boundary hu ht hmax hmin hslide hx
  have hyc : y ∈ closure V ∩ Γ := ⟨subset_closure hy, hγ⟩
  have hc : IsCompact (closure V ∩ Γ) := (isClosed_closure.inter hΓ).isCompact
  have hmem {z : X} (hz : z ∈ closure V ∩ Γ) (hne : u z ≠ t) : z ∈ V :=
    component_relatively_closed hx ⟨hz.1, fun h => hp (h ▸ hz.2), hne⟩
  have hnh {z : X} (hz : z ∈ V) : closure V ∩ Γ ∈ 𝓝[Γ] z :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hz) subset_closure))
      self_mem_nhdsWithin
  rcases lt_or_gt_of_ne (connectedComponentIn_subset R x hy).2 with hlt | hgt
  · obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn ⟨y, hyc⟩ hu.continuousOn
    have hzv := hmem hz ((hm hyc).trans_lt hlt).ne
    exact ⟨z, hzv, hz.2, .inr (Filter.eventually_of_mem (hnh hzv) fun _ ha => hm ha)⟩
  · obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn ⟨y, hyc⟩ hu.continuousOn
    have hzv := hmem hz (hgt.trans_le (hm hyc)).ne'
    exact ⟨z, hzv, hz.2, .inl (Filter.eventually_of_mem (hnh hzv) fun _ ha => hm ha)⟩

/-- §3. P may remove only the closed level circles, retaining
the level arcs. Every component contains a boundary critical point, so the
number of vertices in the resulting cut graph is at most the boundary count.
Local connectedness at the singular point is never needed. -/
theorem cut_components_le_boundary_count (hu : Continuous u) (ht : 0 < t)
    (hmax : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMax u z)
    (hmin : ∀ z ≠ p, z ∉ Γ → ¬ IsLocalMin u z)
    (hslide : ∀ V : Set X, IsOpen V → p ∉ V → Disjoint V Γ → p ∈ closure V →
      ∀ a : ℝ, 0 < a → ∃ z ∈ frontier V, z ≠ p ∧ u z < a)
    (hΓ : IsClosed Γ) (hp : p ∉ Γ) {B : Set X} (hB : B.Finite)
    (hcrit : ∀ z ∈ Γ, IsLocalMaxOn u Γ z ∨ IsLocalMinOn u Γ z → z ∈ B)
    (hreg : t ∉ u '' B) {P : Set X} (ho : IsOpen P) (hpp : p ∉ P)
    (hsub : {z | z ≠ p ∧ u z ≠ t} ⊆ P) :
    (connectedComponentIn P '' P).Finite ∧ (connectedComponentIn P '' P).ncard ≤ B.ncard := by
  have hc : connectedComponentIn P '' P ⊆ connectedComponentIn P '' B := by
    rintro _ ⟨z, hz, rfl⟩
    let V := connectedComponentIn P z
    have hzv : z ∈ V := mem_connectedComponentIn hz
    have hv : V ∈ 𝓝 z := (component_open_away ho hpp).mem_nhds hzv
    have hn : ∃ a ∈ V, u a ≠ t := by
      by_contra hn
      have ht' (a) (ha : a ∈ V) : u a = t :=
        Classical.byContradiction fun he => hn ⟨a, ha, he⟩
      have hlocal : IsLocalMax u z :=
        Filter.eventually_of_mem hv fun a ha => (ht' a ha).trans_le (ht' z hzv).ge
      by_cases hzg : z ∈ Γ
      · exact hreg ⟨z, hcrit z hzg (.inl (hlocal.isLocalMaxOn Γ)), ht' z hzv⟩
      · exact hmax z (fun he => hpp (he ▸ hz)) hzg hlocal
    obtain ⟨a, ha, hat⟩ := hn
    have hap : a ≠ p := fun he => hpp (he ▸ connectedComponentIn_subset P z ha)
    obtain ⟨b, hb, hbg, hext⟩ := region_contains_critical hu ht hmax hmin hslide hΓ hp
      (x := a) ⟨hap, hat⟩
    refine ⟨b, hcrit b hbg hext, ?_⟩
    exact (connectedComponentIn_eq (connectedComponentIn_mono a hsub hb)).symm.trans
      (connectedComponentIn_eq ha).symm
  exact ⟨(hB.image _).subset hc, (ncard_le_ncard hc (hB.image _)).trans (ncard_image_le hB)⟩

end RemovableSingularityLean.FiniteGenus
