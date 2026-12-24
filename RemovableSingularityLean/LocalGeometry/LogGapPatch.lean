/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapFlow
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Localizing the variation to a single sheet patch

§2. After choosing the compact support of the test in the patch
of normal coordinates, cut down the field once more in an ambient window
meeting the sheet only in that patch. This keeps the rest of the sheet
fixed and identifies the deformed set before applying an area formula.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter
open scoped Topology

variable {E W : Type*} [TopologicalSpace E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Every flow of the localized field realizes the height variation.
The patch may cover only a small portion of the sheet. -/
theorem exists_gap_patch_variation {k U : Set E} {S V : Set W} {X n : E → W}
    {h ψ : E → ℝ} {Y : W → W} {δ : ℝ}
    (hk : IsCompact k) (hku : k ⊆ U) (hψ : ContinuousOn ψ k)
    (hsupp : ∀ x ∈ U \ k, ψ x = 0)
    (hn : ∀ x ∈ k, ‖n x‖ = 1)
    (hg : ContinuousOn (fun x => X x + h x • n x) k)
    (ho : IsOpen V) (hkv : (fun x => X x + h x • n x) '' k ⊆ S ∩ V)
    (hpatch : S ∩ V ⊆ (fun x => X x + h x • n x) '' U)
    (hY : ContDiff ℝ 1 Y) (hδ : 0 < δ)
    (hext : ∀ x ∈ U, ∀ r : ℝ, |r| < δ → Y (X x + (h x + r) • n x) = ψ x • n x) :
    let g := fun x => X x + h x • n x
    ∃ Z : W → W, ContDiff ℝ 1 Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ V ∧
      ∀ (a : ℝ) (Φ : ℝ → W → W), 0 < a → Φ 0 = id →
        (∀ y, IsIntegralCurveOn (fun t => Φ t y) (fun _ => Z) (Ioo (-a) a)) →
        ∀ᶠ t in 𝓝 (0 : ℝ), (∀ y ∈ S \ g '' k, Φ t y = y) ∧
          (∀ x ∈ k, Φ t (g x) = X x + (h x + t * ψ x) • n x) ∧
          Φ t '' S = (S \ g '' k) ∪ (fun x => X x + (h x + t * ψ x) • n x) '' k := by
  intro g
  have hc : IsCompact (g '' k) := hk.image_of_continuousOn hg
  obtain ⟨K, hK, hK₁, hK₂⟩ := exists_compact_between hc ho (hkv.trans inter_subset_right)
  obtain ⟨B, hB, hB₁, hB₂⟩ := exists_compact_between hK ho hK₂
  obtain ⟨χ, hχ, -, hχB, hχK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hK.isClosed hB₁
  let Z := fun y => χ y • Y y
  have hZ : ContDiff ℝ 1 Z := hχ.smul hY
  have hz : tsupport Z ⊆ B := by
    apply closure_minimal _ hB.isClosed
    intro y hy
    apply interior_subset
    rw [← hχB]
    intro he
    exact hy (show χ y • Y y = 0 by rw [he, zero_smul])
  have hzero (y : W) (hy : y ∈ S \ g '' k) : Z y = 0 := by
    by_cases h : y ∈ V
    · obtain ⟨x, hx, rfl⟩ := hpatch ⟨hy.1, h⟩
      have hxk : x ∉ k := fun hxk => hy.2 (mem_image_of_mem g hxk)
      have hxy := hext x hx 0 (by rwa [abs_zero])
      rw [add_zero, hsupp x ⟨hx, hxk⟩, zero_smul] at hxy
      exact show χ _ • Y _ = 0 by rw [hxy, smul_zero]
    · by_contra hne
      exact h (hB₂ (hz (subset_closure hne)))
  obtain ⟨r, hr, hnear⟩ := hc.exists_cthickening_subset_open isOpen_interior hK₁
  have he (x : E) (hx : x ∈ k) (b : ℝ) (hb : |b| < min δ r) :
      Z (X x + (h x + b) • n x) = ψ x • n x := by
    have hd : dist (X x + (h x + b) • n x) (g x) ≤ r := by
      unfold g
      rw [add_smul, ← add_assoc, dist_eq_norm, add_sub_cancel_left, norm_smul, hn x hx,
        mul_one, Real.norm_eq_abs]
      exact (lt_min_iff.mp hb).2.le
    have hmem := hnear (mem_cthickening_of_dist_le _ _ r _ (mem_image_of_mem g hx) hd)
    unfold Z
    rw [(hχK _).mp (interior_subset hmem), one_smul, hext x (hku hx) b (lt_min_iff.mp hb).1]
  refine ⟨Z, hZ, hB.of_isClosed_subset (isClosed_tsupport Z) hz, hz.trans hB₂, ?_⟩
  intro a Φ ha h0 hflow
  filter_upwards [gap_flow_eq_of_zero hZ ha h0 hflow,
    gap_flow_eq_height hk hψ hZ (lt_min hδ hr) he ha h0 hflow] with t hf ht
  have hf' : EqOn (Φ t) id (S \ g '' k) := fun y hy => hf y (hzero y hy)
  refine ⟨fun y hy => hf' hy, ht, ?_⟩
  calc
    _ = Φ t '' ((S \ g '' k) ∪ g '' k) := by
      rw [sdiff_union_of_subset (show g '' k ⊆ S from hkv.trans inter_subset_left)]
    _ = _ := by
      rw [image_union, hf'.image_eq, image_id, ← image_comp]
      exact congrArg ((S \ g '' k) ∪ ·) (EqOn.image_eq ht)

end RemovableSingularityLean.LocalGeometry
