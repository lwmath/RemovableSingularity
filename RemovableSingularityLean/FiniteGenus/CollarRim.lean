/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.RoundHomeo
public import RemovableSingularityLean.FiniteGenus.RoundRetract
public import RemovableSingularityLean.FiniteGenus.CutWindow

/-!
# Transport of the boundary components through rounding and attachment

§3. The original boundary lives in the compactified window.
The new boundary is the full outer edge of the collar. Both are images
of the very same subspace by embeddings.
-/

public section

open Set Metric Topology

namespace RemovableSingularityLean.FiniteGenus

private theorem component_count_of_embedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    (connectedComponentIn (range f) '' range f).ncard =
      (connectedComponentIn (univ : Set X) '' univ).ncard := by
  rw [← image_univ, ← components_in_window hf,
    ncard_image_of_injective _ hf.injective.image_injective]

variable {S : Set E3} {u : E3 → ℝ} {t R δ : ℝ}

local notation "V" => level_rim S 0 R u t
local notation "D" => superlevel S 0 R u t
local notation "g" => roundedCut u t R δ
local notation "T" => (Set.ofPred fun x : E3 => x ∈ S ∧ g x ≤ 0)
local notation "Y" => (Set.ofPred fun x : E3 => x ∈ S ∧ g x = 0)

/-- The count in the Euler lower bound is exactly the component count
of the edge of the attached collar. -/
theorem collar_boundary_count (h0 : u 0 = 0) (ht : 0 < t)
    (e : D ≃ₜ T) (he : ∀ x : D, g (e x).val = 0 ↔ dist x.val 0 = R ∨ u x.val = t) :
    let M := collaredCut T Y
    let B := {z ∈ M | z.2 = 1}
    (connectedComponentIn B '' B).ncard = (connectedComponentIn V '' V).ncard := by
  intro M B
  have hx (x : V) : x.val.val ∈ D := by
    have hu : t ≤ u x.val.val := x.property.elim (fun h => le_of_eq h.symm) (fun h => h.2)
    have hn : x.val.val ≠ 0 := by
      intro h
      rw [h, h0] at hu
      exact ht.not_ge hu
    exact ⟨x.val.property.resolve_left hn, hu⟩
  let i : V → D := fun x => ⟨x.val.val, hx x⟩
  have hi : IsEmbedding i := by
    apply (IsEmbedding.of_comp_iff («g» := (Subtype.val : D → E3)) IsEmbedding.subtypeVal).mp
    let K := (insert (0 : E3) (S ∩ closedBall 0 R) : Set E3)
    exact (show IsEmbedding (Subtype.val : K → E3) from IsEmbedding.subtypeVal).comp
      (show IsEmbedding (Subtype.val : V → K) from IsEmbedding.subtypeVal)
  let j : E3 → E3 × ℝ := fun x => (x, 1)
  have hj : IsEmbedding j :=
    IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst (Continuous.prodMk_left _)
  let F : V → E3 × ℝ := j ∘ Subtype.val ∘ e ∘ i
  have hF : IsEmbedding F :=
    hj.comp (IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hi))
  have hr : range F = B := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hy : (e (i x)).val ∈ Y :=
        ⟨(e (i x)).property.1, (he (i x)).mpr
          (x.property.elim (fun h => Or.inr h) (fun h => Or.inl h.1))⟩
      exact ⟨.inr ⟨hy, zero_le_one, le_rfl⟩, rfl⟩
    · rintro ⟨hz, ha⟩
      have hy : z.1 ∈ Y := by
        rcases hz with h | h
        · exact (one_ne_zero (ha.symm.trans h.2)).elim
        · exact h.1
      let y : T := ⟨z.1, hy.1, hy.2.le⟩
      let x := e.symm y
      have hxy : e x = y := e.apply_symm_apply _
      have hface := (he x).mp (by rw [hxy]; exact hy.2)
      let w : V := ⟨⟨x.val, .inr x.property.1⟩,
        hface.elim (fun h => .inr ⟨h, x.property.2⟩) (fun h => .inl h)⟩
      refine ⟨w, ?_⟩
      change ((e x).val, (1 : ℝ)) = z
      rw [hxy]
      exact Prod.ext rfl ha.symm
  have hh := component_count_of_embedding hF
  rw [hr] at hh
  have hv := component_count_of_embedding (f := (Subtype.val : V → _)) IsEmbedding.subtypeVal
  rw [Subtype.range_val] at hv
  exact hh.trans hv.symm

end RemovableSingularityLean.FiniteGenus
