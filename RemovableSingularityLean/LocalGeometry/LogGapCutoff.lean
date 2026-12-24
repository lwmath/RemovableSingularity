/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Ring

/-!
# Admissibility of the logarithmic gap test

§2 of `gaplemma`. The two loci are open relative to
the comparison domain. Compactness controls the quotient only where needed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped NNReal

variable {X : Type*} [MetricSpace X] {U s : Set X} {h φ : X → ℝ} {K : ℝ≥0}

/-- The component hypothesis in §2 makes the positive locus clopen in `U`. -/
theorem isOpen_gap_loci [LocallyConnectedSpace X] (hU : IsOpen U)
    (hcomp : ∀ x ∈ U, (∀ y ∈ connectedComponentIn U x, h y = 0) ∨
      ∀ y ∈ connectedComponentIn U x, 0 < h y) :
    IsOpen (U ∩ {x | 0 < h x}) ∧ IsOpen (U \ (U ∩ {x | 0 < h x})) := by
  constructor
  · refine isOpen_iff_forall_mem_open.2 fun x hx =>
      ⟨connectedComponentIn U x, ?_, hU.connectedComponentIn, mem_connectedComponentIn hx.1⟩
    have hp := (hcomp x hx.1).resolve_left fun he =>
      (show 0 < h x from hx.2).ne' (he x (mem_connectedComponentIn hx.1))
    exact fun y hy => ⟨connectedComponentIn_subset U x hy, hp y hy⟩
  · refine isOpen_iff_forall_mem_open.2 fun x hx =>
      ⟨connectedComponentIn U x, ?_, hU.connectedComponentIn, mem_connectedComponentIn hx.1⟩
    have hz := (hcomp x hx.1).resolve_right fun hp =>
      hx.2 ⟨hx.1, hp x (mem_connectedComponentIn hx.1)⟩
    exact fun y hy => ⟨connectedComponentIn_subset U x hy, fun hpos =>
      (show 0 < h y from hpos.2).ne' (hz y hy)⟩

private theorem locallyLipschitzOn_gap (hφ : LipschitzOnWith K φ s)
    (hh : LocallyLipschitzOn s h) (hp : ∀ x ∈ s, 0 < h x) :
    LocallyLipschitzOn s (fun x => φ x ^ 2 / h x) := by
  intro x hx
  let F : X → ℝ × ℝ := fun y => (φ y, h y)
  have hc : ContinuousWithinAt F s x := (hφ.continuousOn x hx).prodMk (hh.continuousOn x hx)
  have hq : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => z.1 ^ 2 / z.2) (F x) :=
    (contDiffAt_fst.pow 2).div contDiffAt_snd (hp x hx).ne'
  obtain ⟨A, t, ht, hA⟩ := hq.exists_lipschitzOnWith
  obtain ⟨B, u, hu, hB⟩ := hh hx
  refine ⟨A * max K B, (s ∩ u) ∩ F ⁻¹' t,
    inter_mem (inter_mem self_mem_nhdsWithin hu) (hc ht), ?_⟩
  have hF : LipschitzOnWith (max K B) F ((s ∩ u) ∩ F ⁻¹' t) :=
    (hφ.mono (show (s ∩ u) ∩ F ⁻¹' t ⊆ s from fun _ hy => hy.1.1)).prodMk
      (hB.mono (fun _ hy => hy.1.2))
  exact hA.comp hF (fun _ hy => hy.2)

private theorem lipschitzOnWith_gap_of_compact {k : Set X}
    (hk : IsCompact k) (hks : k ⊆ s) (hsupp : ∀ x ∈ s, φ x ≠ 0 → x ∈ k)
    (hφ : LipschitzOnWith K φ s) (hh : LocallyLipschitzOn s h) (hp : ∀ x ∈ s, 0 < h x) :
    ∃ C, LipschitzOnWith C (fun x => φ x ^ 2 / h x) s := by
  obtain ⟨A, hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    ((locallyLipschitzOn_gap hφ hh hp).mono hks)
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn
    ((hφ.continuousOn.div hh.continuousOn (fun x hx => (hp x hx).ne')).mono hks)
  let C := max A (M.toNNReal * K)
  have hcross (x) (hx : x ∈ k) (y) (hy : y ∈ s) (hz : φ y = 0) :
      dist (φ x ^ 2 / h x) (φ y ^ 2 / h y) ≤ (C : ℝ) * dist x y := by
    have hb : ‖φ x / h x‖ ≤ (M.toNNReal : ℝ) := (hM x hx).trans (Real.le_coe_toNNReal M)
    have hd := hφ.dist_le_mul x (hks hx) y hy
    rw [hz, dist_zero_right] at hd
    rw [hz, pow_two (0 : ℝ), zero_mul, zero_div, dist_zero_right,
      show φ x ^ 2 / h x = φ x / h x * φ x by ring, norm_mul]
    calc
      _ ≤ (M.toNNReal : ℝ) * (K * dist x y) :=
        mul_le_mul hb hd (norm_nonneg _) (by positivity)
      _ = ((M.toNNReal * K : ℝ≥0) : ℝ) * dist x y := by rw [NNReal.coe_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg
  refine ⟨C, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hxk : x ∈ k <;> by_cases hyk : y ∈ k
  · exact (hA.dist_le_mul x hxk y hyk).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
  · exact hcross x hxk y hy (not_ne_iff.mp (mt (hsupp y hy) hyk))
  · rw [dist_comm, dist_comm x y]
    exact hcross y hyk x hx (not_ne_iff.mp (mt (hsupp x hx) hxk))
  · have hx0 := not_ne_iff.mp (mt (hsupp x hx) hxk)
    have hy0 := not_ne_iff.mp (mt (hsupp y hy) hyk)
    simp only [hx0, hy0, pow_two, zero_mul, zero_div, dist_self]
    exact mul_nonneg (by positivity) dist_nonneg

/-- §2. Restrict the compact support to the relatively closed positive
locus. The Lipschitz bound may depend on the cutoff and on this particular gap. -/
theorem gap_test_admissible (hsU : s ⊆ U) (hclosed : IsOpen (U \ s))
    (hφ : LipschitzOnWith K φ U) (hc : HasCompactSupport (U.domRestrict φ))
    (hh : LocallyLipschitzOn s h) (hp : ∀ x ∈ s, 0 < h x) :
    HasCompactSupport (s.domRestrict fun x => φ x ^ 2 / h x) ∧
      ∃ C, LipschitzOnWith C (fun x => φ x ^ 2 / h x) s := by
  let k := (Subtype.val '' tsupport (U.domRestrict φ)) \ (U \ s)
  have hk : IsCompact k := (hc.isCompact.image continuous_subtype_val).diff hclosed
  have hks : k ⊆ s := by
    rintro x ⟨⟨y, _, rfl⟩, hx⟩
    exact by_contra fun hy => hx ⟨y.property, hy⟩
  have hsupp (x) (hx : x ∈ s) (hne : φ x ≠ 0) : x ∈ k :=
    ⟨⟨⟨x, hsU hx⟩, subset_closure (show (⟨x, hsU hx⟩ : U) ∈
      Function.support (U.domRestrict φ) from hne), rfl⟩, fun hxs => hxs.2 hx⟩
  refine ⟨?_, lipschitzOnWith_gap_of_compact hk hks hsupp (hφ.mono hsU) hh hp⟩
  have hk' : IsCompact ((Subtype.val : s → X) ⁻¹' k) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hk
    · exact fun x hx => ⟨⟨x, hks hx⟩, rfl⟩
  apply HasCompactSupport.of_support_subset_isCompact hk'
  intro x hx
  apply hsupp x x.property
  intro hz
  exact hx (show φ x ^ 2 / h x = 0 by rw [hz, pow_two, zero_mul, zero_div])

/-- Admissibility on an open coordinate domain. Only the height needs to
be continuously differentiable, and only on the positive locus. -/
theorem gap_test_admissible_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set E} {g f : E → ℝ} (hV : IsOpen V)
    (hcomp : ∀ x ∈ V, (∀ y ∈ connectedComponentIn V x, g y = 0) ∨
      ∀ y ∈ connectedComponentIn V x, 0 < g y)
    (hf : LipschitzOnWith K f V) (hc : HasCompactSupport (V.domRestrict f))
    (hg : ContDiffOn ℝ 1 g (V ∩ {x | 0 < g x})) :
    HasCompactSupport ((V ∩ {x | 0 < g x}).domRestrict fun x => f x ^ 2 / g x) ∧
      ∃ C, LipschitzOnWith C (fun x => f x ^ 2 / g x) (V ∩ {x | 0 < g x}) := by
  obtain ⟨ho, hcl⟩ := isOpen_gap_loci hV hcomp
  refine gap_test_admissible inter_subset_left hcl hf hc ?_ (fun _ hx => hx.2)
  intro x hx
  obtain ⟨A, t, ht, hA⟩ := (hg.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨A, t, mem_nhdsWithin_of_mem_nhds ht, hA⟩

end RemovableSingularityLean.LocalGeometry
