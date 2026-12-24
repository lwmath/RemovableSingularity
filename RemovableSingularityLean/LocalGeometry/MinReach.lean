/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# Comparison with arbitrary short paths by continuous induction

§2. The set of attainable length and endpoint pairs is compact.
A regular inverse branch at each noncentral endpoint continues the
comparison. Allow a small initial error and an arbitrarily small increase
of speed, then remove both using closedness.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {E : Type*} [TopologicalSpace E] [T2Space E]

@[expose] def rayBudget (A : Set (ℝ × E)) (R : ℝ) : Set (ℝ × E) :=
  {p | p.1 ∈ Icc 0 R ∧ ∃ t ≤ p.1, (t, p.2) ∈ A}

omit [T2Space E] in
theorem isCompact_rayBudget {A : Set (ℝ × E)} (hA : IsCompact A) (R : ℝ) :
    IsCompact (rayBudget A R) := by
  let f := fun p : ℝ × (ℝ × E) => (p.1, p.2.2)
  have he : rayBudget A R = f '' ((Icc 0 R ×ˢ A) ∩ {p | p.2.1 ≤ p.1}) := by
    ext ⟨r, y⟩
    constructor
    · rintro ⟨hr, t, ht, hm⟩
      exact ⟨(r, t, y), ⟨⟨hr, hm⟩, ht⟩, rfl⟩
    · rintro ⟨⟨s, t, z⟩, ⟨⟨hs, hm⟩, ht⟩, he'⟩
      cases he'
      exact ⟨hs, t, ht, hm⟩
  rw [he]
  exact ((isCompact_Icc.prod hA).inter_right
    (isClosed_le continuous_snd.fst continuous_fst)).image
      (continuous_fst.prodMk continuous_snd.snd)

/-- Continuous induction on the arclength parameter of a competitor.
The step is one-sided and may depend on the ray and the current time. -/
theorem mem_rayBudget_of_path {A : Set (ℝ × E)} {R L : ℝ} {c : ℝ → E}
    (hA : IsCompact A) (hL : 0 ≤ L) (hl : L < R) (hc : ContinuousOn c (Icc 0 L))
    (h0 : (0, c 0) ∈ A)
    (hstep : ∀ t ∈ Ico 0 L, ∀ T < R, (T, c t) ∈ A → ∀ ε > (0 : ℝ),
      ∀ᶠ s in 𝓝[>] t, s ≤ L → ∃ D ≤ T + (1 + ε) * (s - t) + ε * (if T = 0 then 1 else 0),
        (D, c s) ∈ A) :
    (L, c L) ∈ rayBudget A R := by
  let f := fun ε : ℝ => (1 + ε) * L + ε
  have hf : Continuous f := ((continuous_const.add continuous_id).mul continuous_const).add
    continuous_id
  have hlim : Tendsto (fun ε => (f ε, c L)) (𝓝[>] 0) (𝓝 (L, c L)) := by
    simpa [f] using (hf.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.prodMk_nhds
      (tendsto_const_nhds (x := c L))
  have hr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < R :=
    (hf.continuousWithinAt.tendsto).eventually (Iio_mem_nhds (by simpa [f] using hl))
  refine (isCompact_rayBudget hA R).isClosed.mem_of_tendsto hlim ?_
  filter_upwards [hr, self_mem_nhdsWithin] with ε he (hε : 0 < ε)
  let b := fun t : ℝ => (1 + ε) * t + ε
  have hb (t : ℝ) (ht : t ∈ Icc 0 L) : 0 ≤ b t ∧ b t < R := by
    have hp : 0 < 1 + ε := by linarith
    exact ⟨add_nonneg (mul_nonneg hp.le ht.1) hε.le,
      lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left ht.2 hp.le) _) he⟩
  let S := (fun t => (b t, c t)) ⁻¹' rayBudget A R
  have hclosed : IsClosed (S ∩ Icc 0 L) := by
    rw [inter_comm]
    have hbc : Continuous b := (continuous_const.mul continuous_id).add continuous_const
    exact (hbc.continuousOn.prodMk hc).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_rayBudget hA R).isClosed
  have hi : 0 ∈ S := by
    obtain ⟨h₁, h₂⟩ := hb 0 (left_mem_Icc.mpr hL)
    exact ⟨⟨h₁, h₂.le⟩, 0, h₁, h0⟩
  change L ∈ S
  refine hclosed.mem_of_ge_of_forall_exists_gt hi hL ?_
  rintro t ⟨⟨_, T, hT, hmem⟩, ht⟩
  have htr := hT.trans_lt (hb t (Ico_subset_Icc_self ht)).2
  obtain ⟨s, hstep', hs⟩ := ((hstep t ht T htr hmem ε hε).and (Ioo_mem_nhdsGT ht.2)).exists
  obtain ⟨D, hD, hd⟩ := hstep' hs.2.le
  obtain ⟨h₁, h₂⟩ := hb s ⟨ht.1.trans hs.1.le, hs.2.le⟩
  refine ⟨s, ⟨⟨h₁, h₂.le⟩, D, ?_, hd⟩, hs.1, hs.2.le⟩
  change D ≤ b s
  change T ≤ b t at hT
  split at hD
  · subst T
    dsimp only [b]
    nlinarith [ht.1, mul_nonneg hε.le ht.1]
  · dsimp only [b] at hT ⊢
    linarith

end RemovableSingularityLean.LocalGeometry
