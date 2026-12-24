/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinSurfaceLocal

/-!
# Minimizing geodesics across graph charts

§2. The compact interior region containing the intrinsic ball
may need several graph charts. One global path minimizes on every
subinterval and solves the geodesic equation in local coordinates.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature
open scoped ENNReal

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A unit-speed geodesic is locally represented by a solution of a
graph spray on a time window in the path domain. Both endpoints are
included, with a one-sided window. -/
@[expose] def IsLocallyUnitGeodesic (S : Set Space) (γ : ℝ → Space) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∃ (u : Plane → ℝ) (U : Set Plane) (X : Plane → Space),
    IsMetricGraph u U X S ∧ X '' U ∈ 𝓝[S] (γ t) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ Icc a b ∈ 𝓝[Icc 0 T] t ∧
      ∃ (x y : Plane) (z : ℝ → Plane × Plane), IsUnitGraphRay u U x y (b - a) z ∧
        ∀ s ∈ Icc 0 (b - a), X (z s).1 = γ (a + s)

/-- Existence on an arbitrary compact interior region covered by relative
graph neighborhoods. A zero distance gives a constant path on [0,0]. -/
theorem exists_minimizing_surface_geodesic {S K : Set Space} {p q : Space} {T R : ℝ}
    (hk : IsCompact K) (hks : K ⊆ S)
    (hi : ∀ w ∈ S, intrinsicEDist S p w < ENNReal.ofReal R → w ∈ K)
    (hcharts : ∀ w ∈ K, ∃ (u : Plane → ℝ) (U : Set Plane) (X : Plane → Space),
      IsMetricGraph u U X S ∧ X '' U ∈ 𝓝[S] w)
    (ht : 0 ≤ T) (hlt : T < R) (he : intrinsicEDist S p q = ENNReal.ofReal T) :
    ∃ γ : ℝ → Space, γ 0 = p ∧ γ T = q ∧ MapsTo γ (Icc 0 T) K ∧
      LipschitzOnWith 1 γ (Icc 0 T) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
        intrinsicEDist S (γ a) (γ b) = ENNReal.ofReal (b - a)) ∧
      (0 < T → IsLocallyUnitGeodesic S γ T) := by
  obtain ⟨γ, h0, h1, hm, hl⟩ := exists_min_path_of_intrinsicEDist he ht hlt hk hks hi
  have hd : intrinsicEDist S (γ 0) (γ T) = ENNReal.ofReal T := by rwa [h0, h1]
  refine ⟨γ, h0, h1, hm, hl, fun _ _ => intrinsicEDist_interval_eq (hm.mono_right hks) hl hd,
    ?_⟩
  intro hpos t ht'
  obtain ⟨u, U, X, h, hn⟩ := hcharts _ (hm ht')
  exact ⟨u, U, X, h, hn, h.local_geodesic_of_minimizer hpos (hm.mono_right hks) hl hd ht' hn⟩

end RemovableSingularityLean.LocalGeometry
