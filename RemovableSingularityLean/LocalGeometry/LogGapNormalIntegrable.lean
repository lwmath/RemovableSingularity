/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
public import RemovableSingularityLean.LocalGeometry.LogGapCutoffNeighborhood
public import RemovableSingularityLean.LocalGeometry.LogGapLocalNormal

/-!
# Integrability of the geometric cutoff energy

Reduce to any one smooth local normal near each point of the compact
relative support. This works independently of the vanishing set of the
comparison displacement.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S : Set Space} {φ : Space → ℝ} {K : ℝ≥0}

/-- Local integrability is enough for any density agreeing with the
geometric energy in each regular defining equation. -/
theorem integrableOn_gap_of_local_normal {b : Space → ℝ}
    (hS : embedded_surface S) (hφ : LipschitzOnWith K φ S)
    (hc : HasCompactSupport (S.domRestrict φ))
    (he : ∀ y ∈ S, ∀ f, defines_surface_at 2 f S y →
      b y = gapCutoffEnergy S (gapLocalNormal f) φ y)
    (hz : ∀ y ∈ S, (φ =ᶠ[𝓝[S] y] fun _ => 0) → b y = 0) :
    IntegrableOn b S (surfaceMeasure Space) := by
  have hm := measurableSet_gap_surface hS
  have H (x : S) : ∃ O : Set Space, IsOpen O ∧ x.val ∈ O ∧
      IntegrableOn b (S ∩ O) (surfaceMeasure Space) := by
    obtain ⟨f, V, hv, _, hd, hn, hf⟩ := exists_gap_local_normal hS x.property
    have hx : x.val ∈ V := mem_of_mem_nhds hv
    have hp : gapLocalNormal f x ≠ 0 := norm_ne_zero_iff.mp ((hn _ hx).trans_ne one_ne_zero)
    have ho : ∀ᶠ y in 𝓝[S] x.val, ∀ v, fderiv ℝ f y v = 0 → ⟪gapLocalNormal f y, v⟫ = 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv] with y hy hyv v
      exact ((hf y ⟨hy, hyv⟩).2 v).mp
    obtain ⟨O, hO, hxo, hsub, hI⟩ := exists_gap_cutoff_neighborhood
      (hf _ ⟨x.property, hx⟩).1 x.property (hd.contDiffAt hv).contDiffWithinAt hp ho hv hφ
    exact ⟨O, hO, hxo, hI.congr_fun
      (fun y hy => (he y hy.1 f (hf y ⟨hy.1, hsub hy⟩).1).symm) (hm.inter hO.measurableSet)⟩
  choose O ho hx hi using H
  let k := Subtype.val '' tsupport (S.domRestrict φ)
  have hk : IsCompact k := hc.isCompact.image continuous_subtype_val
  have hks : k ⊆ S := Subtype.coe_image_subset _ _
  have hcov : S ⊆ ⋃ j, O j := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
  obtain ⟨u, hu⟩ := hk.elim_finite_subcover O ho (hks.trans hcov)
  have hsub : k ⊆ ⋃ j ∈ u, S ∩ O j := by
    intro y hy
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hu hy)
    exact mem_iUnion₂.mpr ⟨j, hj, hks hy, hj'⟩
  have hI : IntegrableOn b (⋃ j ∈ u, S ∩ O j) (surfaceMeasure Space) :=
    integrableOn_finset_iUnion.mpr fun j _ => hi j
  refine (hI.mono_set hsub).of_forall_sdiff_eq_zero hm ?_
  intro x hx'
  refine hz x hx'.1 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hk.isClosed.isOpen_compl.mem_nhds hx'.2)] with y hy hyk
  by_contra hn
  exact hyk ⟨⟨y, hy⟩, subset_closure (show (⟨y, hy⟩ : S) ∈
    Function.support (S.domRestrict φ) from hn), rfl⟩

end RemovableSingularityLean.LocalGeometry
