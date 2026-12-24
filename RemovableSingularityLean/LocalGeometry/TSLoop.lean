/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSNormal
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.NormNum

/-!
# Return of a transported normal

§2. Any continuous choice of unit normal along a path returns
to the same value at repeated points. The comparison with a global
field has constant sign on any connected parameter space.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open RemovalCriteria
open scoped Manifold

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

/-- In particular, a continuous lift of a loop cannot reverse the normal. -/
theorem ts_loop {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    {I : Type*} [TopologicalSpace I] [PreconnectedSpace I] {γ n : I → E3}
    (hc : Continuous γ) (hγ : ∀ t, γ t ∈ S)
    (hn : Continuous n) (hu : ∀ t, euclideanUnitNormal S (γ t) (n t))
    {s t : I} (hst : γ s = γ t) : n s = n t := by
  obtain ⟨N,_,hN,hν⟩ := ts_normal hs hp
  have he (u : I) : n u = N (γ u) ∨ n u = -N (γ u) := by
    obtain ⟨hv,_,hf,ht⟩ := hν _ (hγ u)
    obtain ⟨hw,_,hg,ht'⟩ := hu u
    refine hf.normal_eq_or_eq_neg hg (hγ u) (ν := N (γ u)) (η := n u)
      (norm_tangentSpace_vectorSpace.trans hv)
      (norm_tangentSpace_vectorSpace.trans hw) ?_ ?_
    · rw [mfderiv_eq_fderiv]
      exact ht
    · rw [mfderiv_eq_fderiv]
      exact ht'
  have hcomp : Continuous (fun u => N (γ u)) := hN.comp_continuous hc hγ
  let A := {u | n u = N (γ u)}
  have hA : IsClopen A := by
    refine ⟨isClosed_eq hn hcomp,isClosed_compl_iff.mp ?_⟩
    have hcA : Aᶜ = {u | n u = -N (γ u)} := by
      ext u
      refine ⟨(he u).resolve_left,?_⟩
      intro h h'
      have hbad : N (γ u) = -N (γ u) := Eq.trans (Eq.symm h') h
      have hi := congrArg (inner ℝ (N (γ u))) hbad
      rw [inner_neg_right, real_inner_self_eq_norm_sq, (hν _ (hγ u)).1] at hi
      norm_num at hi
    rw [hcA]
    exact isClosed_eq hn hcomp.neg
  rcases isClopen_iff.mp hA with hempty|hall
  · have h (u : I) := (he u).resolve_left (show u ∉ A by rw [hempty]; simp)
    rw [h s, h t, hst]
  · have h (u : I) : n u = N (γ u) := show u ∈ A by rw [hall]; exact mem_univ _
    rw [h s, h t, hst]

end RemovableSingularityLean.LocalGeometry
