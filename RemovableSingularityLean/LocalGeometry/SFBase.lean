/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVBundle
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Multiplicity-one surface varifold

§2. The mass is the normalized Hausdorff area on the surface.
Only the values on the surface of the ambient extension of the Gauss
map enter this measure.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle MeasureTheory
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

open NormedSpace
variable {S : Set N}

theorem sf_plane_nonempty (x : N) : Nonempty (PlaneAt x) := by
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ (TangentSpace I₃ x) by rw [tangent_dimension]; decide)
  exact ⟨normalPlane x (normalize v) (norm_normalize hv)⟩

/-- Unoriented tangent plane, extended off the surface for integration. -/
@[expose] noncomputable def sfGauss (hs : embedded_surface S) (x : N) : AVPlane N := by
  classical
  exact ⟨x,if hx : x ∈ S then hs.tangentPlane x hx else Classical.choice (sf_plane_nonempty x)⟩

theorem sf_gauss (hs : embedded_surface S) {x : N} (hx : x ∈ S) :
    sfGauss hs x = ⟨x,hs.tangentPlane x hx⟩ := by
  simp only [sfGauss,dite_eq_left hx]

theorem sf_base (hs : embedded_surface S) (x : N) : (sfGauss hs x).base = x := rfl

variable [IsManifold I₃ ∞ N] [MeasurableSpace N] [BorelSpace N]

/-- The multiplicity-one varifold of an embedded surface. -/
@[expose] noncomputable def sfSurface (hs : embedded_surface S) : Measure (AVPlane N) :=
  Measure.map (sfGauss hs) ((surfaceMeasure N).restrict S)

end RemovableSingularityLean.LocalGeometry
