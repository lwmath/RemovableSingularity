/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundSeam
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Retracting the attached collar onto the rounded cut

§3. Contract the transverse coordinate, fixing the entire
original domain throughout the homotopy.
-/

public section

open Set ContinuousMap

namespace RemovableSingularityLean.FiniteGenus

variable {D Y : Set E3}

/-- Linear contraction of a collar segment stays in the union. -/
theorem collaredCut_scale {x : E3} {a s : ℝ} (hz : (x, a) ∈ collaredCut D Y)
    (hs : s ∈ Icc (0 : ℝ) 1) : (x, s * a) ∈ collaredCut D Y := by
  rcases hz with h | h
  · have ha : a = 0 := h.2
    exact .inl ⟨h.1, show s * a = 0 by rw [ha, mul_zero]⟩
  · have ha : a ∈ Icc (0 : ℝ) 1 := h.2
    exact .inr ⟨h.1, mul_nonneg hs.1 ha.1, (mul_le_of_le_one_left ha.1 hs.2).trans ha.2⟩

/-- Attaching the product collar preserves the homotopy type. -/
@[expose] noncomputable def collaredCutEquiv (h : Y ⊆ D) :
    D ≃ₕ collaredCut D Y := by
  let i : C(D, collaredCut D Y) :=
    ⟨fun x => ⟨(x.val, 0), .inl ⟨x.property, rfl⟩⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let r : C(collaredCut D Y, D) :=
    ⟨fun z => ⟨z.val.1, z.property.elim (fun h => h.1) (fun hz => h hz.1)⟩,
      continuous_subtype_val.fst.subtype_mk _⟩
  refine ⟨i, r, ?_, ?_⟩
  · exact Homotopic.refl _
  · refine ⟨⟨⟨fun p => ⟨(p.2.val.1, p.1.val * p.2.val.2),
      collaredCut_scale p.2.property p.1.property⟩, ?_⟩, ?_, ?_⟩⟩
    · exact ((continuous_subtype_val.comp continuous_snd).fst.prodMk
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd).snd)).subtype_mk _
    · intro z
      exact Subtype.ext (Prod.ext rfl (zero_mul _))
    · intro z
      exact Subtype.ext (Prod.ext rfl (one_mul _))

end RemovableSingularityLean.FiniteGenus
