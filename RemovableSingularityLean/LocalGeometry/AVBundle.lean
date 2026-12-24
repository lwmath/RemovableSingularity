/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.PlaneEnergy

/-!
# Unoriented varifolds

§2. The bundle of two-planes has the quotient topology
from the Riemannian unit normal bundle. A varifold will be a positive
Borel measure on this space. There is no requirement that it be a
graph over the base, rectifiable, or given by surface measure.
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

/-- Unit tangent vectors, viewed as representatives of unoriented normals. -/
abbrev AVUnit (N : Type*) [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)] :=
  {p : TangentBundle I₃ N // ‖p.2‖ = 1}

/-- The Grassmann bundle of unoriented two-planes. -/
structure AVPlane (N : Type*) [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)] where
  base : N
  plane : PlaneAt base

/-- Identify the two choices of unit normal. -/
@[expose] noncomputable def avForget (p : AVUnit N) : AVPlane N :=
  ⟨p.val.1, normalPlane p.val.1 p.val.2 p.property⟩

@[expose] noncomputable def avRep (P : AVPlane N) : AVUnit N :=
  ⟨⟨P.base,(exists_normal_of_plane P.plane).choose⟩,
    (exists_normal_of_plane P.plane).choose_spec.choose⟩

theorem av_forget_rep (P : AVPlane N) : avForget (avRep P) = P := by
  obtain ⟨x,Q⟩ := P
  exact congrArg (AVPlane.mk x) (exists_normal_of_plane Q).choose_spec.choose_spec

/-- A function of normals which is even descends independently of representatives. -/
theorem av_even {f : (x : N) → TangentSpace I₃ x → ℝ}
    (h : ∀ x n, f x (-n) = f x n) (p : AVUnit N) :
    f (avRep (avForget p)).val.1 (avRep (avForget p)).val.2 = f p.val.1 p.val.2 := by
  obtain ⟨⟨x,n⟩,hn⟩ := p
  let Q := normalPlane x n hn
  obtain he | he := (normalPlane_eq_iff (exists_normal_of_plane Q).choose_spec.choose hn).mp
    (exists_normal_of_plane Q).choose_spec.choose_spec
  · exact congrArg (f x) he
  · exact (congrArg (f x) he).trans (h x n)

variable [IsManifold I₃ ∞ N]

noncomputable instance : TopologicalSpace (AVPlane N) :=
  TopologicalSpace.coinduced (avForget (N := N)) inferInstance

noncomputable instance : MeasurableSpace (AVPlane N) := borel _
instance : BorelSpace (AVPlane N) := ⟨rfl⟩

theorem av_base_continuous : Continuous (AVPlane.base (N := N)) :=
  continuous_coinduced_dom.mpr ((FiberBundle.continuous_proj E3
    (fun x : N => TangentSpace I₃ x)).comp continuous_subtype_val)

theorem av_forget_continuous : Continuous (avForget (N := N)) :=
  continuous_coinduced_rng

end RemovableSingularityLean.LocalGeometry
