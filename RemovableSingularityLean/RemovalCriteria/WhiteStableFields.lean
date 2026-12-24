/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhitePatchFields
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Tactic.NormNum

/-!
# Extending a local test field for stability

§1 and §3. Localize the original variation once. For every local
replacement vanishing near the missing point, add back the unmodified
exterior part. A closed neighborhood of the point then misses the supports
of both the replacement and the resulting ambient field.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Bundle Set Filter Topology
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]

/-- Paste a local replacement into an ambient variation, keeping the localization fixed
while the replacement and the neighborhood removed from its support may vary. -/
theorem white_stable_fields {X : (x : N) → TangentSpace I₃ x} {p : N} {U W : Set N}
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hU : IsOpen U) (hp : p ∈ U) (hXW : closure {x | X x ≠ 0} ⊆ W) (hUW : U ⊆ W) :
    ∃ (ψ : N → ℝ) (P : (x : N) → TangentSpace I₃ x),
      ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ ∧ ψ p = 1 ∧ {x | 0 < ψ x} ⊆ U ∧
      ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (P x)) ∧
      closure {x | P x ≠ 0} ⊆ U ∧
      ∀ Q : (x : N) → TangentSpace I₃ x,
        ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Q x)) →
        closure {x | Q x ≠ 0} ⊆ U →
        (∀ᶠ x in 𝓝 p, Q x = 0) →
        (∀ x, ψ x ≤ 7 / 8 → Q x = P x) →
        ∃ (Y : (x : N) → TangentSpace I₃ x) (K : Set N),
          ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)) ∧
          IsClosed K ∧ K ∈ 𝓝 p ∧ K ⊆ {x | 1 / 2 ≤ ψ x} ∧
          closure {x | Y x ≠ 0} ⊆ W \ K ∧ Disjoint K (closure {x | Q x ≠ 0}) ∧
          (∀ x, 1 / 8 ≤ ψ x → P x = X x ∧ Q x = Y x) ∧
          (∀ x, ψ x ≤ 7 / 8 → Y x = X x ∧ Q x = P x) := by
  obtain ⟨ψ, P, _, _, hψ, hψp, hψU, hP, _, _, hPU, _, _, hPX, _⟩ :=
    white_patch_fields hX hU hp hXW
  refine ⟨ψ, P, hψ, hψp, hψU, hP, hPU, ?_⟩
  intro Q hQ hQU hQ₀ hQP
  let Y : (x : N) → TangentSpace I₃ x := fun x => X x - P x + Q x
  have hQY (x) (hx : 1 / 8 ≤ ψ x) : Q x = Y x := by
    simp only [Y, (hPX x hx).1, sub_self, zero_add]
  have hYX (x) (hx : ψ x ≤ 7 / 8) : Y x = X x := by
    simp only [Y, hQP x hx, sub_add_cancel]
  have hbound : closure {x | Y x ≠ 0} ⊆
      closure {x | Q x ≠ 0} ∪ (closure {x | X x ≠ 0} ∩ {x | ψ x ≤ 1 / 8}) := by
    refine closure_minimal ?_ (isClosed_closure.union
      (isClosed_closure.inter (isClosed_le hψ.continuous continuous_const)))
    intro x hx
    by_cases h : 1 / 8 ≤ ψ x
    · exact Or.inl (subset_closure (fun hz => hx ((hQY x h).symm.trans hz)))
    · have h' := (lt_of_not_ge h).le
      exact Or.inr ⟨subset_closure (fun hz => hx ((hYX x (h'.trans (by norm_num))).trans hz)), h'⟩
  have hmiss : (closure {x | Q x ≠ 0})ᶜ ∈ 𝓝 p := by
    apply isClosed_closure.compl_mem_nhds
    rw [mem_closure_iff_frequently]
    exact fun hf => hf (hQ₀.mono fun _ hz hn => hn hz)
  have hhalf : {x | 1 / 2 ≤ ψ x} ∈ 𝓝 p :=
    hψ.continuous.continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (show 1 / 2 < ψ p by rw [hψp]; norm_num))
  obtain ⟨K, hpK, hK, hsub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hhalf hmiss)
  refine ⟨Y, K, (hX.sub_section hP).add_section hQ, hK, hpK, fun _ hx => (hsub hx).1, ?_,
    Set.disjoint_left.mpr (fun _ hx => (hsub hx).2),
    fun x hx => ⟨(hPX x hx).1, hQY x hx⟩, fun x hx => ⟨hYX x hx, hQP x hx⟩⟩
  intro x hx
  rcases hbound hx with hq | ⟨hx', hlow⟩
  · exact ⟨hUW (hQU hq), fun hk => (hsub hk).2 hq⟩
  · exact ⟨hXW hx', fun hk => (show ¬ (1 / 2 : ℝ) ≤ 1 / 8 by norm_num)
      (le_trans (hsub hk).1 hlow)⟩

end RemovableSingularityLean.RemovalCriteria
