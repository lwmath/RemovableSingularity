/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand

/-!
# Finite neighborhoods for nearby fibers

§5. Cover the compact fiber by finitely many interiors. The
remaining compact parameter set has closed image missing the given
point, so the same neighborhoods work for all nearby fibers.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology

theorem flux_fiber {X : ℝ × ℝ → E3} {x : E3} {A : Set (ℝ × ℝ)}
    {B : (ℝ × ℝ) → Set (ℝ × ℝ)} (hA : IsCompact A) (hc : ContinuousOn X A)
    (hB : ∀ p ∈ A, X p = x → B p ∈ 𝓝 p) :
    ∃ C : Set (ℝ × ℝ), C.Finite ∧ C ⊆ {p ∈ A | X p = x} ∧
      ∀ᶠ y in 𝓝 x, ∀ q ∈ A, X q = y → ∃ p ∈ C, q ∈ B p := by
  let D := {p ∈ A | X p = x}
  have hD : IsCompact D := hA.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hA.isClosed (isClosed_singleton (x := x)))
    (fun _ hp => hp.1)
  have hcov : D ⊆ ⋃ p ∈ D, interior (B p) :=
    fun p hp => mem_iUnion₂.mpr ⟨p, hp, mem_interior_iff_mem_nhds.mpr (hB p hp.1 hp.2)⟩
  obtain ⟨C, hCD, hC, hsub⟩ := hD.elim_finite_subcover_image (fun _ _ => isOpen_interior) hcov
  let V := ⋃ p ∈ C, interior (B p)
  have hv : IsOpen V := isOpen_biUnion (fun _ _ => isOpen_interior)
  have hr := ((hA.diff hv).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hx : x ∉ X '' (A \ V) := by
    rintro ⟨q, hq, he⟩
    exact hq.2 (hsub ⟨hq.1, he⟩)
  refine ⟨C, hC, hCD, ?_⟩
  filter_upwards [hr.isOpen_compl.mem_nhds hx] with y hy
  intro q hq he
  have hqv : q ∈ V := by
    by_contra hn
    exact hy ⟨q, ⟨hq, hn⟩, he⟩
  obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp hqv
  exact ⟨p, hp, interior_subset h⟩

end RemovableSingularityLean.IntrinsicFlux
