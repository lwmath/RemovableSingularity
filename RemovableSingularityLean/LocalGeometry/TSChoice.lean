/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TSCompatible
public import RemovableSingularityLean.LocalGeometry.TSTransition
import RemovableSingularityLean.LocalGeometry.TSCharts

/-!
# Choosing compatible local equations

§2. Restrict the regular-equation neighborhoods to the
punctured ball and glue the two choices of sign there. The functions
and signs are then indexed by ambient points for use on the surface
and on its complement.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

/-- Local defining functions and signs whose comparisons agree near each point. -/
theorem ts_choice {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀) :
    ∃ (f : E3 → E3 → ℝ) (d : E3 → Bool),
      (∀ x ∈ P₀, defines_surface_at 2 (f x) S x) ∧
      ∀ x ∈ P₀, ∀ᶠ y in 𝓝 x, (d y ^^ tsFlip S (f y) (f x) y) = d x := by
  classical
  have H (x : E3) : ∃ f : E3 → ℝ, x ∈ P₀ →
      ∀ᶠ y in 𝓝 x, defines_surface_at 2 f S y := by
    by_cases hx : x ∈ P₀
    · obtain ⟨f,V,hV,hxV,h⟩ := ts_chart hs hp hx
      exact ⟨f,fun _ => (hV.eventually_mem hxV).mono fun y hy => (h y hy).1⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using H
  let V : P₀ → Set P₀ := fun i =>
    Subtype.val ⁻¹' interior {x | defines_surface_at 2 (f i.val) S x}
  let τ : P₀ → P₀ → P₀ → Bool := fun i j x => tsFlip S (f i.val) (f j.val) x.val
  have hd (i x : P₀) (h : x ∈ V i) : defines_surface_at 2 (f i.val) S x.val :=
    interior_subset (show x.val ∈ interior {y | defines_surface_at 2 (f i.val) S y} from h)
  have hloc (i j x : P₀) (hi : x ∈ V i) (hj : x ∈ V j) :
      ∀ᶠ y in 𝓝 x, τ i j y = τ i j x :=
    continuous_subtype_val.continuousAt.eventually (ts_flip_local (hd i x hi) (hd j x hj))
  obtain ⟨d,hd'⟩ := ts_compatible V (fun _ => isOpen_interior.preimage continuous_subtype_val)
    (fun x => mem_interior_iff_mem_nhds.mpr (hf x.val x.property)) τ
    (fun _ _ _ => ts_flip_self _ _ _) hloc
    (fun i j k x hi hj hk => ts_flip_cocycle (hd i x hi) (hd j x hj) (hd k x hk))
  let b : E3 → Bool := fun y => if hy : y ∈ P₀ then d ⟨y,hy⟩ else false
  have hb (x : P₀) : b x.val = d x := dite_eq_left x.property
  refine ⟨f,b,fun x hx => (hf x hx).self_of_nhds,?_⟩
  intro x hx
  have ho : IsOpen P₀ := isOpen_ball.sdiff isClosed_singleton
  rw [← ho.nhdsWithin_eq hx, nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  filter_upwards [hd' ⟨x,hx⟩] with y hy
  rw [hb y,show b x = d ⟨x,hx⟩ from hb ⟨x,hx⟩]
  exact hy

end RemovableSingularityLean.LocalGeometry
