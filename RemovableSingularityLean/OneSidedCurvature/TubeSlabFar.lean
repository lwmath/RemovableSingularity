/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabStoppedCount
import RemovableSingularityLean.OneSidedCurvature.TubeSlabIntegrate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-!
# Integrating the stopped sections

§4. Near each starting point the horizontal inverse
recovers every other nearby point of the good region. Its speed
bound permits integration of the stopped-patch count over the disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {G : Set E3} {P : E3 → Plane}

open scoped NNReal

private theorem tube_slab_local_speed {M : Set E3} {x : E3} {r : ℝ} {u : Plane → E3}
    (hp : Continuous P) (hmg : M ⊆ G) (hx : x ∈ M)
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hreg : ∀ {D : Set Plane} {u : Plane → E3}, IsOpen D → ContinuousOn u D →
      (∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
      ∀ y ∈ D, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2)
    (hr : 0 < r) (hu : u (P x) = x) (hc : ContinuousOn u (ball (P x) r))
    (hm : ∀ y ∈ ball (P x) r, u y ∈ G ∧ P (u y) = y) :
    ∃ V ∈ 𝓝[M] x, ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ 2 * dist (P y) (P z) := by
  have hb : LipschitzOnWith 2 u (ball (P x) r) := by
    have h := hreg isOpen_ball hc hm
    refine (convex_ball _ _).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun a ha => (h a ha).1.differentiableAt (by decide)) ?_
    intro a ha
    rw [← NNReal.coe_le_coe,coe_nnNorm,NNReal.coe_ofNat]
    exact (h a ha).2
  obtain ⟨g,hg⟩ := hloc x (hmg hx)
  have hlim : Tendsto (u ∘ P) (𝓝[M] x) (𝓝[G] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (hc.continuousAt (ball_mem_nhds _ hr)).tendsto.comp
        (hp.continuousWithinAt (s := M) (x := x))
      rwa [hu] at h
    · filter_upwards [hp.continuousWithinAt.preimage_mem_nhdsWithin
        (ball_mem_nhds (P x) hr)] with y hy
      exact (hm _ hy).1
  let V := {z | P z ∈ ball (P x) r ∧ u (P z) = z}
  have hv : V ∈ 𝓝[M] x := by
    filter_upwards [hlim.eventually hg,hg.filter_mono (nhdsWithin_mono x hmg),
      hp.continuousWithinAt.preimage_mem_nhdsWithin (ball_mem_nhds (P x) hr)] with y hy hy' hyb
    change g (P (u (P y))) = u (P y) at hy
    rw [(hm _ hyb).2] at hy
    exact ⟨hyb,hy.symm.trans hy'⟩
  refine ⟨V,hv,?_⟩
  intro y hy z hz
  have h := hb.dist_le_mul _ hy.1 _ hz.1
  rwa [hy.2,hz.2,NNReal.coe_ofNat] at h

theorem tube_slab_far :
    ∃ c : ℝ, 0 < c ∧ ∀ {S Z M G : Set E3} {P : E3 → Plane} {p : Plane} {R t : ℝ},
    LipschitzWith 1 P →
    (∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z) →
    (∀ {D : Set Plane} {u : Plane → E3}, IsOpen D → ContinuousOn u D →
      (∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
      ∀ y ∈ D, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2) →
    G ⊆ S → 0 < t → t ≤ R →
    let D := ball p R
    let A := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E t}
    let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (6 * t)}
    (∀ q ∈ S, P q ∈ D → q ∉ A →
      ∃ g : Plane → E3, g (P q) = q ∧ ContinuousOn g (ball (P q) (t / 4)) ∧
        ∀ y ∈ ball (P q) (t / 4), g y ∈ G ∧ P (g y) = y) →
    MeasurableSet M →
    (∀ x ∈ M, x ∈ S ∧ x ∉ A ∧ P x ∈ D ∧ ¬(∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u D ∧ ∀ y ∈ D, u y ∈ G ∧ P (u y) = y)) →
    μ M * E (c * (t / 1024) ^ 2) ≤ 4 * (μ V * surfaceMeasure Plane D) := by
  obtain ⟨c,hc,hcount⟩ := tube_slab_stopped_count
  refine ⟨c,hc,?_⟩
  intro S Z M G P p R t hp hloc hreg hgs ht hR D A V hchart hm hfar
  have hmg : M ⊆ G := by
    intro x hx
    obtain ⟨hx',ha,hp',_⟩ := hfar x hx
    obtain ⟨u,hu,_,h⟩ := hchart x hx' hp' ha
    exact hu ▸ (h _ (mem_ball_self (by positivity))).1
  refine tube_slab_integrate hp.continuous isOpen_ball.measurableSet
    (fun x hx => (hfar x hx).2.2.1)
    (fun y _ => hcount hp hloc hreg hgs ht hR hchart hfar y) hm ?_
  intro x hx
  obtain ⟨hx',ha,hp',_⟩ := hfar x hx
  obtain ⟨u,hu,hc',h⟩ := hchart x hx' hp' ha
  exact tube_slab_local_speed hp.continuous hmg hx hloc hreg (by positivity) hu hc' h


end RemovableSingularityLean.OneSidedCurvature
