/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabStop
import RemovableSingularityLean.OneSidedCurvature.TubeSlabDisk
import RemovableSingularityLean.OneSidedCurvature.TubeSlabLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A patch for every stopped section

§4. A stopped section has a convex domain reaching
its original fiber. A smaller closed disk in this domain gives
a compact patch of controlled projected area, including for a
stop close to the boundary of the base disk.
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

theorem tube_slab_patch {S Z : Set E3} {p : Plane} {x : E3} {R t : ℝ}
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hreg : ∀ {D : Set Plane} {u : Plane → E3}, IsOpen D → ContinuousOn u D →
      (∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
      ∀ y ∈ D, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2)
    (hgs : G ⊆ S) (ht : 0 < t) (hR : t ≤ R) :
    let D := ball p R
    let A := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E t}
    let V := {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (6 * t)}
    (∀ q ∈ S, P q ∈ D → q ∉ A →
      ∃ g : Plane → E3, g (P q) = q ∧ ContinuousOn g (ball (P q) (t / 4)) ∧
        ∀ y ∈ ball (P q) (t / 4), g y ∈ G ∧ P (g y) = y) →
    x ∈ S → x ∉ A → P x ∈ D → ¬(∃ u : Plane → E3, u (P x) = x ∧ ContinuousOn u D ∧ ∀ y ∈ D, u y ∈ G ∧ P (u y) = y) →
    ∃ (T : Set Plane) (u : Plane → E3) (K : Set E3),
      Convex ℝ T ∧ P x ∈ T ∧ u (P x) = x ∧ ContinuousOn u T ∧
      (∀ y ∈ T, u y ∈ G ∧ P (u y) = y) ∧ K ⊆ u '' T ∧ IsCompact K ∧
      K ⊆ V ∧ ∃ w, ball w (t / 1024) ⊆ P '' K := by
  intro D A V hchart hx hxa hpx hno
  obtain ⟨r,u,hr,hu,hc,hm,z,hz,hza⟩ :=
    (tube_slab_stop hloc hgs ht hx hxa hpx hchart).resolve_left hno
  let T := D ∩ ball (P x) r
  have hct : Convex ℝ T := (convex_ball _ _).inter (convex_ball _ _)
  have hto : IsOpen T := isOpen_ball.inter isOpen_ball
  have hr' := lt_of_lt_of_le (by positivity : 0 < t / 16) hr
  obtain ⟨w,hw⟩ := tube_slab_disk (by positivity : 0 < t / 16)
    (by linarith only [ht,hR]) hr hpx hz
  let B := closedBall w (t / 1024)
  have hb : B ⊆ T ∩ ball z (t / 16) :=
    (closedBall_subset_ball (by linarith only [ht] : t / 1024 < t / 16 / 32)).trans hw
  have hbt : B ⊆ T := hb.trans inter_subset_left
  refine ⟨T,u,u '' B,hct,⟨hpx,mem_ball_self hr'⟩,hu,hc,hm,image_mono hbt,
    (isCompact_closedBall _ _).image_of_continuousOn (hc.mono hbt),?_,w,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨_,q,hq,hqz⟩ := hza
    have hzy := tube_slab_length hct (fun a ha => hgs (hm a ha).1)
      (hreg hto hc hm) hz (hbt hy)
    have hdist : dist z y < t / 16 := (dist_comm _ _).trans_lt (mem_ball.mp (hb hy).2)
    have hbound : intrinsicEDist S (u z) (u y) < E (5 * t) :=
      hzy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 5 * t)).mpr
        (by linarith only [ht,hdist]))
    refine ⟨hgs (hm y (hbt hy)).1,q,hq,?_⟩
    have h := (intrinsicEDist_triangle S q (u z) (u y)).trans_lt (ENNReal.add_lt_add hqz hbound)
    rwa [← ENNReal.ofReal_add ht.le (by positivity),show t + 5 * t = 6 * t by ring] at h
  · intro y hy
    have hy' : y ∈ B := ball_subset_closedBall hy
    exact ⟨u y,mem_image_of_mem u hy',(hm y (hbt hy')).2⟩


end RemovableSingularityLean.OneSidedCurvature
