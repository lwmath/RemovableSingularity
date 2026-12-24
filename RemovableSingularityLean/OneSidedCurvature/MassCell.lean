/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCover
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Countable

/-!
# Nearest-center cells in the intrinsic metric

§4. Resolve distance ties by a fixed numbering. This gives
disjoint cells even on the bisectors. Every intermediate point of a
minimizing path from the center stays in the same cell.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry
open scoped ENNReal

variable {S C : Set E3} {t : ℝ} {x y z : E3} {rank : E3 → ℕ}

local notation "δ" => intrinsicEDist S

@[expose] def massCell (S C : Set E3) (rank : E3 → ℕ) (t : ℝ) (z : E3) : Set E3 :=
  {x ∈ S | intrinsicEDist S z x < ENNReal.ofReal (2 * t) ∧ ∀ w ∈ C,
    intrinsicEDist S z x < intrinsicEDist S w x ∨
      (intrinsicEDist S z x ≤ intrinsicEDist S w x ∧ rank z ≤ rank w)}

theorem massCell_disjoint (hr : InjOn rank C) :
    C.PairwiseDisjoint (massCell S C rank t) := by
  intro z hz w hw hne
  refine disjoint_left.mpr ?_
  intro x hx hy
  rcases hx.2.2 w hw with h | ⟨h,hrz⟩ <;> rcases hy.2.2 z hz with g | ⟨g,hrw⟩
  · exact h.not_ge g.le
  · exact h.not_ge g
  · exact g.not_ge h
  · exact hne (hr hz hw (le_antisymm hrz hrw))

theorem massCell_cover (hc : C.Finite) (hx : x ∈ S) (hz : z ∈ C)
    (hd : δ x z < ENNReal.ofReal (2 * t)) (rank : E3 → ℕ) :
    ∃ w ∈ C, x ∈ massCell S C rank t w := by
  obtain ⟨w,hw,hmin⟩ := Set.exists_min_image C (fun u => δ u x) hc ⟨z,hz⟩
  let D := {u ∈ C | δ u x = δ w x}
  have hd' : D.Finite := hc.subset (fun _ hu => hu.1)
  obtain ⟨u,hu,hr⟩ := Set.exists_min_image D rank hd' ⟨w,hw,rfl⟩
  refine ⟨u,hu.1,hx,?_,?_⟩
  · rw [hu.2]
    rw [intrinsicEDist_comm S x z] at hd
    exact (hmin z hz).trans_lt hd
  intro v hv
  have he : δ u x ≤ δ v x := hu.2.le.trans (hmin v hv)
  rcases he.eq_or_lt with he' | he'
  · exact Or.inr ⟨he,hr v ⟨hv,he'.symm.trans hu.2⟩⟩
  · exact Or.inl he'

theorem massCell_intermediate (hx : x ∈ massCell S C rank t z) (hy : y ∈ S)
    (he : δ z x = δ z y + δ y x) : y ∈ massCell S C rank t z := by
  have hfin : δ y x ≠ ⊤ := by
    have h := hx.2.1
    rw [he] at h
    exact ne_of_lt ((le_add_of_nonneg_left bot_le).trans_lt (h.trans ENNReal.ofReal_lt_top))
  refine ⟨hy,(le_add_of_nonneg_right bot_le).trans_lt (he ▸ hx.2.1),?_⟩
  intro w hw
  rcases hx.2.2 w hw with h | ⟨h,hr⟩
  · exact Or.inl (lt_of_not_ge fun hle =>
      h.not_ge ((intrinsicEDist_triangle S w y x).trans ((add_le_add_left hle _).trans_eq he.symm)))
  · refine Or.inr ⟨?_,hr⟩
    exact (ENNReal.add_le_add_iff_left hfin).mp (by
      rw [add_comm, add_comm (δ y x) (δ w y), ← he]
      exact h.trans (intrinsicEDist_triangle S w y x))

end RemovableSingularityLean.OneSidedCurvature
