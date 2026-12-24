/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceLocal
public import RemovableSingularityLean.LocalGeometry.LogGapSurfaceDomain
public import RemovableSingularityLean.LocalGeometry.LogGapSheetData

/-!
# Local integrability from a choice of unit normal

Only a local normal field on the base enters this argument. In
particular, the curvature term is controlled also on components
where the comparison displacement is identically zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Frobenius

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Shape" => Matrix (Fin 2) (Fin 2) ℝ

variable {S V : Set Space} {p : Space} {f φ : Space → ℝ}
  {d : Space → Space} {K : ℝ≥0}

/-- Find a relative neighborhood inside the prescribed normal patch.
No stationarity, smallness or orientation of the whole base is required. -/
theorem exists_gap_cutoff_neighborhood
    (hf : defines_surface_at 2 f S p) (hp : p ∈ S)
    (hd : ContDiffWithinAt ℝ 1 d S p) (hp' : d p ≠ 0)
    (ho : ∀ᶠ y in 𝓝[S] p, ∀ v, fderiv ℝ f y v = 0 → ⟪d y, v⟫ = 0)
    (hV : V ∈ 𝓝 p) (hφ : LipschitzOnWith K φ S) :
    ∃ O : Set Space, IsOpen O ∧ p ∈ O ∧ S ∩ O ⊆ V ∧
      IntegrableOn (gapCutoffEnergy S d φ) (S ∩ O) (surfaceMeasure Space) := by
  obtain ⟨X, u, Q, i, e, hu, h0, hx, hc, hinj, hQ, hcov, hbase, _, hn, hh,
      hpos, hunit, hi, _, he, hA, hdX, hdn⟩ :=
    exists_gap_sheet_data (T := univ) hf hp hd hp' ho (Eventually.of_forall fun _ => mem_univ _)
  let n := fun x => NormedSpace.normalize (d (X x))
  obtain ⟨s, hs, hs0, hsu, ⟨J, hl⟩, hrel, _, hVs, _⟩ :=
    exists_gap_interior (Y := X) (U := univ) (Λ := univ) hu h0 hx hc hQ
      (hcov u (hu.mem_nhds h0)) hc.continuousOn hV univ_mem zero_lt_one (subset_univ _)
  have hXs : MapsTo X s S := fun _ ha => hbase (hsu ha)
  have hQs := fun x (ha : x ∈ s) => hQ x (hsu ha)
  obtain ⟨t, O, ht, _, htc, hts, hO, hpO, him, _⟩ :=
    exists_gap_surface_piece hs hs0 hx hXs hQs hrel
  refine ⟨O, hO, hpO, ?_, ?_⟩
  · rw [him]
    rintro _ ⟨x, ha, rfl⟩
    exact mem_of_mem_nhds (hVs x (hts (subset_closure ha)))
  · rw [him]
    exact (integrableOn_gap_surface_piece (i := i) (e := e) (A := gapShape n i e)
      hs hXs hQs hrel (fun x ha => hdX x (hsu ha)) (fun x ha => hunit x (hsu ha))
      (fun x ha => hi x (hsu ha)) (fun x ha => hdn x (hsu ha)) (hc.mono hsu) (hinj.mono hsu)
      hl (fun v => (he v).mono hsu) (hA.mono hsu) (hh.mono hsu)
      (fun x ha => hpos x (hsu ha)) hφ ht htc hts).2

end RemovableSingularityLean.LocalGeometry
