/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
import RemovableSingularityLean.LocalGeometry.ChartDensity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Equality of normal components in local coordinates

§2. The difference of the two velocities belongs to
the kernel of a local regular equation. The chart preserves this
condition by the chain rule, without any choice of orientation.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology
open scoped Manifold ContDiff

local notation "I₃" => 𝓘(ℝ, E3)

local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] {S U V : Set N} {e : OpenPartialHomeomorph N E3}

/-- Relative closedness passes to the chart, with no restriction
on accumulation at the boundary of the chart target. -/
theorem nc_chart_proper (hp : proper_in S V) :
    proper_in (e '' (S ∩ e.source)) (e '' (e.source ∩ V)) := by
  constructor
  · exact image_mono fun _ hx => ⟨hx.2,hp.1 hx.1⟩
  · rintro _ ⟨hcl,x,hx,rfl⟩
    have hm : MapsTo e.symm (e '' (S ∩ e.source)) S := by
      rintro _ ⟨y,hy,rfl⟩
      rw [e.left_inv hy.2]
      exact hy.1
    have hc := e.continuousAt_symm (e.map_source hx.1)
    have h : e.symm (e x) ∈ closure S :=
      closure_mono hm.image_subset (mem_closure_image hc hcl)
    rw [e.left_inv hx.1] at h
    exact mem_image_of_mem e ⟨hp.2 ⟨h,hx.2⟩,hx.1⟩

variable [ChartedSpace E3 N]

/-- The actual coordinate surface is embedded. -/
theorem nc_chart_embedded (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hs : embedded_surface S) : embedded_surface (e '' (S ∩ e.source)) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨f,hf⟩ := hs x hx.1
  have hf' : defines_surface_at 2 f S (e.symm (e x)) := by rwa [e.left_inv hx.2]
  exact ⟨_,defines_surface_at_chart (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) (e.map_source hx.2) hf'⟩

/-- Two fields with the same normal component still have the same normal
component after passage to their coordinate representatives. -/
theorem nc_chart_tangent {X Y : (x : N) → TangentSpace I₃ x} {P Q : E3 → E3}
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (hu : U ⊆ e.source)
    (hx : ∀ y ∈ e.target, mfderiv I₃ I₃ e.symm y (P y) = X (e.symm y))
    (hy : ∀ y ∈ e.target, mfderiv I₃ I₃ e.symm y (Q y) = Y (e.symm y))
    (htan : ∀ x ∈ S ∩ U, ∃ f : N → ℝ, defines_surface_at 2 f S x ∧
      mfderiv I₃ I₁ f x (Y x - X x) = 0) :
    ∀ y ∈ (e '' (S ∩ e.source)) ∩ (e '' U), ∃ f : E3 → ℝ,
      defines_surface_at 2 f (e '' (S ∩ e.source)) y ∧ fderiv ℝ f y ((Q-P) y) = 0 := by
  rintro y ⟨hS,hU⟩
  rw [inter_comm, e.image_source_inter_eq'] at hS
  have hu' : e.symm y ∈ U := by
    obtain ⟨x,hx,rfl⟩ := hU
    rwa [e.left_inv (hu hx)]
  obtain ⟨f,hf,hv⟩ := htan _ ⟨hS.2,hu'⟩
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  refine ⟨_,defines_surface_at_chart (contMDiffOn_of_mem_maximalAtlas he) hs hS.1 hf,?_⟩
  have hd := (hs.contMDiffAt (e.open_target.mem_nhds hS.1)).mdifferentiableAt (by simp)
  have heq := mfderiv_comp_apply y (hf.1.mdifferentiableAt (by decide)) hd
    ((Q y : TangentSpace I₃ y) - P y)
  have hsub : mfderiv I₃ I₃ e.symm y (Q y - P y) = Y (e.symm y) - X (e.symm y) := by
    exact (map_sub (mfderiv I₃ I₃ e.symm y) (Q y) (P y)).trans
      (congrArg₂ (· - ·) (hy _ hS.1) (hx _ hS.1))
  rw [hsub,hv,mfderiv_eq_fderiv] at heq
  exact heq

end RemovableSingularityLean.LocalGeometry
