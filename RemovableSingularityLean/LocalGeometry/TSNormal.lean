/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSChoice
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import Mathlib.Tactic.NormNum

/-!
# Continuous Euclidean unit normal

§2. A compatible change of sign makes the normalized gradient
of each local defining equation agree with the chosen field nearby
on the surface. In fact the field is locally the restriction of a
C¹ vector field.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open RemovalCriteria

private theorem ts_orient {a b c : Bool} (hd : (a ^^ b) = c) {v w : E3}
    (hv : v = if b then -w else w) :
    (if a then -v else v) = (if c then -w else w) := by
  subst c v
  cases a <;> cases b <;> simp

/-- On the surface the compatible signs give a single C¹ unit normal field. -/
theorem ts_normal_of_choice {S U : Set E3} {f : E3 → E3 → ℝ} {d : E3 → Bool}
    (hs : S ⊆ U) (hf : ∀ x ∈ U, defines_surface_at 2 (f x) S x)
    (hd : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, (d y ^^ tsFlip S (f y) (f x) y) = d x) :
    ∃ N : E3 → E3, ContDiffOn ℝ 1 N S ∧ ContinuousOn N S ∧
      ∀ x ∈ S, euclideanUnitNormal S x (N x) := by
  let N := fun x => if d x then -gapLocalNormal (f x) x else gapLocalNormal (f x) x
  have hc : ContDiffOn ℝ 1 N S := by
    intro x hx
    have H := gap_local_normal_eventually (hf x (hs hx))
    let g : E3 → E3 := fun y => if d x then -gapLocalNormal (f x) y else gapLocalNormal (f x) y
    have hg : ContDiffAt ℝ 1 g x := by
      have h := H.self_of_nhds.1
      cases hdx : d x
      · simpa only [g, hdx, Bool.false_eq_true, ↓reduceIte] using h
      · simpa only [g, hdx, ↓reduceIte] using h.neg
    refine hg.contDiffWithinAt.congr_of_eventuallyEq (f₁ := N) ?_ rfl
    filter_upwards [self_mem_nhdsWithin, (hd x (hs hx)).filter_mono nhdsWithin_le_nhds,
      H.filter_mono nhdsWithin_le_nhds] with y hy hbit h
    exact ts_orient hbit (ts_flip_normal hy (hf y (hs hy)) h.2.2.1)
  refine ⟨N,hc,hc.continuousOn,?_⟩
  intro x hx
  have h := hf x (hs hx)
  obtain ⟨_,hn,_,ht⟩ := (gap_local_normal_eventually h).self_of_nhds
  refine ⟨?_,f x,⟨h.1.of_le (by norm_num),h.2⟩,?_⟩
  · dsimp [N]
    split <;> simp [hn]
  · intro v hv
    dsimp [N]
    split <;> simp [inner_neg_left, (ht v).mp hv]

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

/-- No orientation hypothesis on the properly embedded surface is needed. -/
theorem ts_normal {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀) :
    ∃ N : E3 → E3, ContDiffOn ℝ 1 N S ∧ ContinuousOn N S ∧
      ∀ x ∈ S, euclideanUnitNormal S x (N x) := by
  obtain ⟨_,_,hf,hd⟩ := ts_choice hs hp
  exact ts_normal_of_choice hp.1 hf hd

end RemovableSingularityLean.LocalGeometry
