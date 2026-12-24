/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.Foundations.Localization

/-!
# Restricting the slab estimates to a union of components

§4. Remove the closure of the omitted sheets from the
open window. On this smaller open set the two surfaces agree, so
the energy along a supported flow agrees there too. Properness then
extends the variation tests back to the full window.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology RemovalCriteria

variable {F : E3 → E3 → ℝ} {S U T V : Set E3}

theorem tube_slab_restrict_test {W : Set E3} {test : (ℝ → ℝ) → Prop}
    (hp : proper_in T V) (hw : IsOpen W) (hwu : W ⊆ U) (ht : T ⊆ W) (he : S ∩ W = T)
    (h : variation_test (N := E3) F S U test) : variation_test (N := E3) F T V test := by
  refine weight_variation hp hw ht ?_
  intro X hx A ha hk haw hs
  obtain ⟨ε,Φ,e,hε,hφ,hf,hen,hg⟩ := h X hx A ha hk (haw.trans hwu) hs
  refine ⟨ε,Φ,e,hε,hφ,hf,?_,hg⟩
  intro t htime
  have heA : S ∩ A = T ∩ A := by
    rw [← he,inter_assoc,inter_eq_self_of_subset_right (subset_closure.trans haw)]
  have he' : (Φ t '' S) ∩ A = (Φ t '' T) ∩ A := by
    rw [variation_flow_inter hx hφ hf hs htime,variation_flow_inter hx hφ hf hs htime,heA]
  refine (hen t htime).congr_surface fun x hxa => ?_
  filter_upwards [ha.mem_nhds hxa] with y hya
  exact ⟨fun hy => (show y ∈ Φ t '' T ∩ A from he' ▸ ⟨hy,hya⟩).1,
    fun hy => (show y ∈ Φ t '' S ∩ A from he' ▸ ⟨hy,hya⟩).1⟩

theorem tube_slab_restrict (hs : embedded_surface S) (hp : proper_in S U)
    (hstat : stationary F S U) (hstable : stable F S U)
    (hor : ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧ ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (hv : IsOpen V) (hvu : V ⊆ U) (ht : T ⊆ S ∩ V)
    (ho : ∀ x ∈ T, T ∈ 𝓝[S] x) (hc : ∀ x ∈ S ∩ V, x ∉ T → Tᶜ ∈ 𝓝[S] x) :
    embedded_surface T ∧ proper_in T V ∧ stationary F T V ∧ stable F T V ∧
    ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ V →
      ∃ N : E3 → E3, ContinuousOn N (T ∩ W) ∧ ∀ y ∈ T ∩ W, euclideanUnitNormal T y (N y) := by
  have hts := ht.trans inter_subset_left
  have hp' : proper_in T V := by
    refine ⟨ht.trans inter_subset_right,?_⟩
    intro x hx
    have hxs := hp.2 ⟨closure_mono hts hx.1,hvu hx.2⟩
    by_contra hn
    obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc x ⟨hxs,hx.2⟩ hn)
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx.1 O hO
    exact hsub ⟨hy,hts hy'⟩ hy'
  let W := V ∩ (closure (S \ T))ᶜ
  have hw : IsOpen W := hv.inter isClosed_closure.isOpen_compl
  have htw : T ⊆ W := by
    intro x hx
    refine ⟨(ht hx).2,?_⟩
    intro hcl
    obtain ⟨O,hO,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ho x hx)
    obtain ⟨y,hy,hy',hn⟩ := mem_closure_iff_nhds.mp hcl O hO
    exact hn (hsub ⟨hy,hy'⟩)
  have he : S ∩ W = T := by
    refine Subset.antisymm ?_ (subset_inter hts htw)
    exact fun x hx => by_contra fun hn => hx.2.2 (subset_closure ⟨hx.1,hn⟩)
  have hwu : W ⊆ U := inter_subset_left.trans hvu
  refine ⟨he ▸ hs.inter_open hw,hp',tube_slab_restrict_test hp' hw hwu htw he hstat,
    tube_slab_restrict_test hp' hw hwu htw he hstable,?_⟩
  intro A ha hk hav
  obtain ⟨N,hN,hn⟩ := hor A ha hk (hav.trans hvu)
  have hsub : T ∩ A ⊆ S ∩ A := inter_subset_inter_left A hts
  refine ⟨N,hN.mono hsub,?_⟩
  intro y hy
  obtain ⟨hu,f,hf,hker⟩ := hn y (hsub hy)
  refine ⟨hu,f,hf.congr ?_,hker⟩
  filter_upwards [hw.mem_nhds (htw hy.1)] with z hz
  change z ∈ S ↔ z ∈ T
  rw [← he]
  exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩

end RemovableSingularityLean.OneSidedCurvature
