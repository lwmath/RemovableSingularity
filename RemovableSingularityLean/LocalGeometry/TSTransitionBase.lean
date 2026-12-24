/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal
import Mathlib.Tactic.NormNum

/-!
# Transition signs for local defining equations

§2. Off the surface, compare the signs of two defining
equations. On the surface, compare their normalized gradients.
These transitions obey the same cocycle law in both regions.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace Manifold

variable {S : Set E3} {x : E3} {f g h : E3 → ℝ}

/-- The transition bit is true when the defining equations select opposite sides. -/
@[expose] noncomputable def tsFlip (S : Set E3) (f g : E3 → ℝ) (x : E3) : Bool := by
  classical
  exact if x ∈ S then decide (gapLocalNormal f x ≠ gapLocalNormal g x)
    else (decide (0 < f x) ^^ decide (0 < g x))

theorem ts_flip_self (S : Set E3) (f : E3 → ℝ) (x : E3) : tsFlip S f f x = false := by
  simp [tsFlip]

theorem ts_flip_symm (S : Set E3) (f g : E3 → ℝ) (x : E3) :
    tsFlip S f g x = tsFlip S g f x := by
  classical
  simp only [tsFlip, ne_comm (a := gapLocalNormal f x) (b := gapLocalNormal g x), Bool.xor_comm]

theorem ts_flip_normal (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    (hg : defines_surface_at 2 g S x) :
    gapLocalNormal f x = if tsFlip S f g x then -gapLocalNormal g x else gapLocalNormal g x := by
  classical
  have hf' : defines_surface_at 1 f S x := ⟨hf.1.of_le (by norm_num), hf.2⟩
  have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num), hg.2⟩
  have hf₀ := (gap_local_normal_eventually hf).self_of_nhds
  have hg₀ := (gap_local_normal_eventually hg).self_of_nhds
  simp only [tsFlip, hx, ↓reduceIte, decide_eq_true_eq]
  split
  · next he =>
    refine (hg'.normal_eq_or_eq_neg hf' hx (ν := gapLocalNormal g x) (η := gapLocalNormal f x)
      (norm_tangentSpace_vectorSpace.trans hg₀.2.1)
      (norm_tangentSpace_vectorSpace.trans hf₀.2.1) ?_ ?_).resolve_left he
    · rw [mfderiv_eq_fderiv]
      exact fun _ => (hg₀.2.2.2 _).mp
    · rw [mfderiv_eq_fderiv]
      exact fun _ => (hf₀.2.2.2 _).mp
  · next he => exact not_ne_iff.mp he

private theorem ts_xor_comp {a b c : Bool} {v : E3} (hv : ‖v‖ = 1)
    (h : (if a then -v else v) =
      if b then -(if c then -v else v) else (if c then -v else v)) : a = (b ^^ c) := by
  have hne : v ≠ -v := by
    intro he
    have hi := congrArg (inner ℝ v) he
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hv] at hi
    norm_num at hi
  cases a <;> cases b <;> cases c <;> simp_all [hne.symm]

theorem ts_flip_cocycle (hf : defines_surface_at 2 f S x)
    (hg : defines_surface_at 2 g S x) (hh : defines_surface_at 2 h S x) :
    tsFlip S f h x = (tsFlip S f g x ^^ tsFlip S g h x) := by
  by_cases hx : x ∈ S
  · refine ts_xor_comp (gap_local_normal_eventually hh).self_of_nhds.2.1 ?_
    rw [← ts_flip_normal hx hg hh, ← ts_flip_normal hx hf hg, ← ts_flip_normal hx hf hh]
  · have he (a b c : Bool) : (a ^^ c) = ((a ^^ b) ^^ (b ^^ c)) := by decide +revert
    simp only [tsFlip, hx, ↓reduceIte]
    exact he _ _ _

end RemovableSingularityLean.LocalGeometry
