/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxArcOpen
public import RemovableSingularityLean.IntrinsicFlux.FluxFinite
public import RemovableSingularityLean.IntrinsicFlux.FluxSingle
import RemovableSingularityLean.IntrinsicFlux.FluxSard

/-!
# Transverse levels of the intrinsic radius

§5. The compact working set has only finitely many vertex
values. A countable cover by regular arcs handles all remaining
interface points, including components that meet no vertex.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

open MeasureTheory

theorem flux_levels {S P K : Set E3} {d k : ℝ} (hs : embedded_surface S)
    (hd : 0 < d) (hk : 0 < k) (hPS : P ⊆ S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hloc : ∀ x ∈ K, ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
        (∀ u ∈ C, ∀ v ∈ C, u x = v x → G S u x = G S v x → u = v) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧
            fluxRadius S P d k y ≤ u y) :
    let s := fluxRadius S P d k
    ∀ᵐ r : ℝ, ∀ x ∈ K, s x = r → ¬ fluxVertex S s x ∧
      (x ∈ fluxInterface S s → ∃ (γ : ℝ → E3) (t : ℝ), γ t = x ∧
        ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0 ∧ ContDiffAt ℝ 2 (s ∘ γ) t ∧
        deriv (s ∘ γ) t ≠ 0 ∧
        ∀ᶠ u in 𝓝 t, γ u ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ u)) := by
  intro s
  let V := {x ∈ K | fluxVertex S s x}
  have hf : V.Finite := flux_vertices_finite hs hd hk hPS hK hKS hloc
  have hn : ∀ᵐ r : ℝ, r ∉ s '' V :=
    measure_eq_zero_iff_ae_notMem.mp ((hf.image s).countable.measure_zero volume)
  let A := {x ∈ K | x ∈ fluxInterface S s ∧ ¬ fluxVertex S s x}
  rcases A.eq_empty_or_nonempty with hem|hne
  · filter_upwards [hn] with r hr x hx he
    have hv : ¬ fluxVertex S s x := fun h => hr ⟨x,⟨hx,h⟩,he⟩
    exact ⟨hv,fun hi => (hem.subset (show x ∈ A from ⟨hx,hi,hv⟩)).elim⟩
  let : Nonempty A := hne.to_subtype
  have hcharts (x : A) : ∃ (U : Set E3) (γ : ℝ → E3), IsOpen U ∧ (x : E3) ∈ U ∧
      ∀ y ∈ fluxInterface S s ∩ U, ∃ t, γ t = y ∧
        ContDiffAt ℝ 2 γ t ∧ deriv γ t ≠ 0 ∧ ContDiffAt ℝ 2 (s ∘ γ) t ∧
        ∀ᶠ u in 𝓝 t, γ u ∈ fluxInterface S s ∧ ¬ fluxVertex S s (γ u) := by
    obtain ⟨C,hC,_,hu,harr,hm⟩ := hloc x x.property.1
    have ha := flux_active hs hd hk hPS hC harr hm
    exact flux_arc_open (flux_arc hs (hKS x.property.1) hC hu hm ha
      x.property.2.1 x.property.2.2)
  choose U γ ho hx hγ using hcharts
  obtain ⟨i,hi⟩ := (HereditarilyLindelofSpace.isLindelof A).indexed_countable_subcover
    U ho (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩)
  filter_upwards [hn,flux_ae_family (fun n => s ∘ γ (i n))] with r hr hreg x hx he
  have hv : ¬ fluxVertex S s x := fun h => hr ⟨x,⟨hx,h⟩,he⟩
  refine ⟨hv,?_⟩
  intro hint
  obtain ⟨n,hU⟩ := mem_iUnion.mp (hi (show x ∈ A from ⟨hx,hint,hv⟩))
  obtain ⟨t,ht,hc,hder,hct,hl⟩ := hγ (i n) x ⟨hint,hU⟩
  exact ⟨γ (i n),t,ht,hc,hder,hct,hreg n t (hct.differentiableAt (by decide))
    ((congrArg s ht).trans he),hl⟩

end RemovableSingularityLean.IntrinsicFlux
