/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDouble
import RemovableSingularityLean.IntrinsicFlux.FluxTieArc

/-!
# Regular arcs of the intrinsic interface

§5. Away from the vertices the two local branches cut out the
actual intrinsic interface. The radius restricted to this arc is C²,
even though the minimum need not be differentiable across it.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

variable {S : Set E3} {s : E3 → ℝ} {x : E3} {C : Set (E3 → ℝ)}

theorem flux_arc (hs : embedded_surface S) (hx : x ∈ S) (hC : C.Finite)
    (hu : ∀ u ∈ C, ∀ v ∈ C, u x = v x → G S u x = G S v x → u = v)
    (hm : ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, s y = u y) ∧
      ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧ s y ≤ u y)
    (ha : ∀ᶠ y in 𝓝[S] x, ∀ v, v ∈ fluxIncoming S s y ↔
      ∃ u ∈ C, s y = u y ∧ G S u y = v)
    (hi : x ∈ fluxInterface S s) (hn : ¬ fluxVertex S s x) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ ContDiffAt ℝ 2 γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ContDiffAt ℝ 2 (s ∘ γ) 0 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ t)) ∧
      ∃ z : E3 → ℝ, Continuous z ∧ z x = 0 ∧ (∀ᶠ t in 𝓝 0, z (γ t) = t) ∧
        ∀ᶠ y in 𝓝[fluxInterface S s] x, γ (z y) = y := by
  obtain ⟨u,huc,v,hvc,he,he',hne,ht⟩ := flux_double hs hx hC hu hm ha hi hn
  have hc := (hm.self_of_nhdsWithin hx).2
  obtain ⟨γ,h0,hγ,hd,hmem,z,hz,hz0,hleft,hright⟩ :=
    flux_tie_arc hs hx (hc u huc).1 (hc v hvc).1 (he.symm.trans he') hne
  have htend : Tendsto γ (𝓝 0) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0 ▸ hγ.continuousAt,hmem.mono fun _ h => h.1⟩
  have hnear := htend.eventually ht
  refine ⟨γ,h0,hγ,hd,?_,?_,z,hz,hz0,hleft,?_⟩
  · have hh : ContDiffAt ℝ 2 u (γ 0) := by rw [h0]; exact (hc u huc).1
    apply (hh.comp 0 hγ).congr_of_eventuallyEq
    filter_upwards [hmem,hnear] with t h ht
    exact ht.1.trans (min_eq_left h.2.le)
  · filter_upwards [hmem,hnear,htend.eventually (flux_isolated hs hx hC hu hm ha)]
      with t h ht hno
    exact ⟨ht.2.2.mpr h.2,fun hv => hn (hno hv ▸ hv)⟩
  have hs' : fluxInterface S s ⊆ S := fun _ h => h.1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono x hs' ht,
    nhdsWithin_mono x hs' hright] with y hy h he
  exact he (h.2.2.mp hy)

end RemovableSingularityLean.IntrinsicFlux
