/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Separation of the moving patch in normal coordinates

§2. A single time interval keeps the perturbed compact patch in both
the coordinate tube and the ambient window. Injectivity of these coordinates
separates it from the fixed part of the sheet, including at the support boundary.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "W" => EuclideanSpace ℝ (Fin 3)

/-- For small times the moved graph is injective on the compact patch and disjoint
from the fixed part of the sheet. The full graph near each patch point still lies
in the union, even if the point is on the boundary of the compact set. -/
theorem gap_graph_motion {X n : E → W} {h ψ : E → ℝ} {U k : Set E} {S V : Set W}
    {P : Set (E × ℝ)} (hk : IsCompact k) (hku : k ⊆ U) (hu : IsOpen U) (hV : IsOpen V)
    (hks : (fun x => X x + h x • n x) '' k ⊆ S ∩ V)
    (hbase : (fun x => X x + h x • n x) '' U ⊆ S)
    (hpatch : S ∩ V ⊆ (fun x => X x + h x • n x) '' U)
    (hP : IsOpen P) (hi : InjOn (fun p : E × ℝ => X p.1 + p.2 • n p.1) P)
    (hp : ∀ x ∈ U, (x, h x) ∈ P)
    (hX : ContinuousOn X U) (hn : ContinuousOn n U) (hh : ContinuousOn h U)
    (hψ : ContinuousOn ψ U) (hsupp : ∀ x ∈ U \ k, ψ x = 0) :
    let f := fun x => X x + h x • n x
    ∀ᶠ t in 𝓝 (0 : ℝ),
      let g := fun x => X x + (h x + t * ψ x) • n x
      (∀ x ∈ k, (x, h x + t * ψ x) ∈ P) ∧ InjOn g k ∧ g '' k ⊆ V ∧
        Disjoint (S \ f '' k) (g '' k) ∧
        ∀ x ∈ k, ∀ᶠ y in 𝓝 x, g y ∈ (S \ f '' k) ∪ g '' k := by
  intro f
  let z := fun (t : ℝ) x => h x + t * ψ x
  have htime : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ k,
      (x, z t x) ∈ P ∧ X x + z t x • n x ∈ V := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hU := hu.mem_nhds (hku hx)
    have hz : ContinuousAt (fun p : ℝ × E => z p.1 p.2) (0, x) :=
      ((hh.continuousAt hU).comp continuousAt_snd).add
        (continuousAt_fst.mul ((hψ.continuousAt hU).comp continuousAt_snd))
    have hg : ContinuousAt (fun p : ℝ × E => X p.2 + z p.1 p.2 • n p.2) (0, x) :=
      ((hX.continuousAt hU).comp continuousAt_snd).add
        (hz.smul ((hn.continuousAt hU).comp continuousAt_snd))
    have h0 : z 0 x = h x := by simp only [z, zero_mul, add_zero]
    refine ((continuousAt_snd.prodMk hz).eventually (hP.eventually_mem ?_)).and
      (hg.eventually (hV.eventually_mem ?_))
    · simpa only [h0] using hp x (hku hx)
    · simpa only [h0] using (hks (mem_image_of_mem f hx)).2
  filter_upwards [htime] with t ht
  intro g
  have hq (x : E) (hx : x ∈ k) : (x, z t x) ∈ P := (ht x hx).1
  have hv : g '' k ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ht x hx).2
  refine ⟨hq, ?_, hv, ?_, ?_⟩
  · intro x hx y hy he
    exact congrArg Prod.fst (hi (hq x hx) (hq y hy) he)
  · rw [Set.disjoint_left]
    rintro _ hy ⟨x, hx, rfl⟩
    obtain ⟨y, hyU, he⟩ := hpatch ⟨hy.1, hv (mem_image_of_mem g hx)⟩
    have hxy : y = x := congrArg Prod.fst (hi (hp y hyU) (hq x hx) he)
    exact hy.2 ⟨y, hxy.symm ▸ hx, he⟩
  · intro x hx
    filter_upwards [hu.eventually_mem (hku hx)] with y hy
    by_cases hyk : y ∈ k
    · exact Or.inr (mem_image_of_mem g hyk)
    have hgy : g y = f y := by simp only [g, f, hsupp y ⟨hy, hyk⟩, mul_zero, add_zero]
    rw [hgy]
    refine Or.inl ⟨hbase (mem_image_of_mem f hy), ?_⟩
    rintro ⟨u, hu', he⟩
    have huy : u = y := congrArg Prod.fst (hi (hp u (hku hu')) (hp y hy) he)
    exact hyk (huy ▸ hu')

end RemovableSingularityLean.LocalGeometry

end
