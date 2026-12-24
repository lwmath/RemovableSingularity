/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxVertex

/-!
# Finite vertex set on each compact subregion

§5. On a compact set avoiding the centers the isolated-triple
neighborhoods have a finite subcover. This works also at nonvertices,
so no separate closedness hypothesis on the vertex set is necessary.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "G" => gapBaseGradient

theorem flux_vertices_finite {S P K : Set E3} {d k : ℝ} (hs : embedded_surface S)
    (hd : 0 < d) (hk : 0 < k) (hPS : P ⊆ S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hloc : ∀ x ∈ K, ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
        (∀ u ∈ C, ∀ v ∈ C, u x = v x → G S u x = G S v x → u = v) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖G S u y‖ = 1 ∧
            fluxRadius S P d k y ≤ u y) :
    {x ∈ K | fluxVertex S (fluxRadius S P d k) x}.Finite := by
  let V := fluxVertex S (fluxRadius S P d k)
  let N := fun x => {y | V y → y = x}
  have hn (x) (hx : x ∈ K) : N x ∈ 𝓝[K] x := by
    obtain ⟨C,hC,_,hu,ha,hm⟩ := hloc x hx
    exact nhdsWithin_mono x hKS (flux_isolated hs (hKS hx) hC hu hm
      (flux_active hs hd hk hPS hC ha hm))
  obtain ⟨I,_,hi⟩ := hK.elim_nhdsWithin_subcover N hn
  refine I.finite_toSet.subset ?_
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hi hx.1)
  exact (hxy hx.2).symm ▸ hy

end RemovableSingularityLean.IntrinsicFlux
