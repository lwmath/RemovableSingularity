/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAtoms
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Linarith

/-!
# Finiteness of the actual normal count

§6. Properness makes the set of heights compact.
Each noncentral hit provides a relatively open graph through both
itself and the central sheet. If there are no other hits, the
count consists only of its central atom.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Real Set
open scoped Topology ENNReal

open Metric
local notation "E" => ENNReal.ofReal

open LocalGeometry
open OneSidedCurvature
open scoped RealInnerProductSpace ContDiff NNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

theorem band_point_dist {x n : E3} (hn : ‖n‖ = 1) (t : ℝ) :
    ‖bandPoint x n t - x‖ = |t| * ‖x‖ := by
  rw [bandPoint,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_mul,abs_norm]

theorem band_atoms_compact {S : Set E3} {x n : E3} {T : ℝ}
    (hp : proper_in S P₀) (h : ∀ t : ℝ, |t| ≤ T → bandPoint x n t ∈ P₀) :
    IsCompact (bandAtoms S x n T) := by
  have he : bandAtoms S x n T = Icc (-T) T ∩ bandPoint x n ⁻¹' closure S := by
    ext t
    exact ⟨fun ht => ⟨abs_le.mp ht.1,subset_closure ht.2⟩,
      fun ht => ⟨abs_le.mpr ht.1,hp.2 ⟨ht.2,h t (abs_le.mpr ht.1)⟩⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_closure.preimage (band_point_continuous x n))

theorem band_atoms_finite {S : Set E3} {x n : E3} {T a C H ε : ℝ}
    (hx : 0 < ‖x‖) (hn : ‖n‖ = 1) (ha : 0 < a)
    (hk : IsCompact (bandAtoms S x n T))
    (h : ∀ t ∈ bandAtoms S x n T, t ≠ 0 →
      ∃ e : E3, (e = n ∨ e = -n) ∧ x + (|t| * ‖x‖) • e = bandPoint x n t ∧
        tubeFixedHeight S x e a (|t| * ‖x‖) C H ε) :
    (bandAtoms S x n T).Finite := by
  let A := bandAtoms S x n T
  have hiso (t : ℝ) (ht : t ∈ A) (ht' : t ≠ 0) :
      (∀ᶠ u in 𝓝[A] 0, u = 0) ∧ (∀ᶠ u in 𝓝[A] t, u = t) := by
    obtain ⟨e,he,heq,i,u,v,_,_,hi,hu,hv,hu0,_,hv0,_⟩ := h t ht ht'
    refine ⟨band_atom_isolated hx hn he ha hi hu ?_,band_atom_isolated hx hn he ha hi hv ?_⟩
    · simp [hu0,bandPoint]
    · rw [hv0,mul_div_cancel₀ _ ha.ne',heq]
  by_cases hn' : ∃ t ∈ A, t ≠ 0
  · obtain ⟨u,hu,hu'⟩ := hn'
    apply hk.finite
    rw [isDiscrete_iff_nhdsWithin]
    intro t ht
    refine le_antisymm ?_ (pure_le_nhdsWithin ht)
    rw [← principal_singleton,le_principal_iff]
    by_cases h0 : t = 0
    · subst t
      exact (hiso u hu hu').1
    exact (hiso t ht h0).2
  · exact (finite_singleton 0).subset fun t ht => by
      exact show t = 0 from Classical.byContradiction fun hne => hn' ⟨t,ht,hne⟩

end RemovableSingularityLean.Weights
