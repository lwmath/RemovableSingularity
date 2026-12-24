/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabUnique
public import RemovableSingularityLean.OneSidedCurvature.MassPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extension of a horizontal section to the next layer

§4. Each chart agrees with the old section on a
convex overlap. Use half its radius for extension. Two charts used
at a new point then overlap at one of their centers, so uniqueness
makes the extension independent of the chosen chart.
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

theorem tube_slab_glue {D T : Set Plane} {u : Plane → E3} {r : ℝ}
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hc : Convex ℝ D) (hu : ContinuousOn u D) (hm : ∀ y ∈ D, u y ∈ G ∧ P (u y) = y)
    (hr : 0 < r) (ht : ∀ y ∈ T, ∃ a ∈ D, dist y a < r / 2)
    (hchart : ∀ a ∈ D, ∃ g : Plane → E3, g a = u a ∧ ContinuousOn g (ball a r) ∧
      ∀ y ∈ ball a r, g y ∈ G ∧ P (g y) = y) :
    ∃ v : Plane → E3, ContinuousOn v T ∧ (∀ y ∈ T, v y ∈ G ∧ P (v y) = y) ∧
      EqOn v u (T ∩ D) := by
  classical
  choose! g hg hcg hpg using hchart
  have hold (a) (ha : a ∈ D) : EqOn (g a) u (ball a r ∩ D) :=
    tube_slab_unique hloc ((convex_ball _ _).inter hc)
      ((hcg a ha).mono inter_subset_left) (hu.mono inter_subset_right)
      (fun y hy => hpg a ha y hy.1) (fun y hy => hm y hy.2)
      (show a ∈ ball a r ∩ D from ⟨mem_ball_self hr,ha⟩) (hg a ha)
  have he (y a b : Plane) (ha : a ∈ D) (hb : b ∈ D)
      (hya : dist y a < r / 2) (hyb : dist y b < r / 2) : g a y = g b y := by
    have hab : b ∈ ball a r := by
      rw [mem_ball]
      linarith only [dist_triangle b y a,dist_comm b y,hya,hyb]
    have hba : g a b = g b b := (hold a ha ⟨hab,hb⟩).trans (hg b hb).symm
    have heq : EqOn (g a) (g b) (ball a r ∩ ball b r) :=
      tube_slab_unique hloc ((convex_ball _ _).inter (convex_ball _ _))
        ((hcg a ha).mono inter_subset_left) ((hcg b hb).mono inter_subset_right)
        (fun z hz => hpg a ha z hz.1) (fun z hz => hpg b hb z hz.2)
        (show b ∈ ball a r ∩ ball b r from ⟨hab,mem_ball_self hr⟩) hba
    exact heq ⟨hya.trans (half_lt_self hr),hyb.trans (half_lt_self hr)⟩
  choose! a ha hya using ht
  let v := fun y => g (a y) y
  have hy (y) (h : y ∈ T) : y ∈ ball (a y) r := (hya y h).trans (half_lt_self hr)
  refine ⟨v,?_,fun y h => hpg _ (ha y h) y (hy y h),?_⟩
  · intro y h
    have hnear : v =ᶠ[𝓝[T] y] g (a y) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds
          (show y ∈ ball (a y) (r / 2) from hya y h))] with z hz hz'
      exact he z _ _ (ha z hz) (ha y h) (hya z hz) hz'
    exact ((hcg _ (ha y h)).continuousAt (isOpen_ball.mem_nhds
      (hy y h))).continuousWithinAt.congr_of_eventuallyEq hnear rfl
  · exact fun y h => hold _ (ha y h.1) ⟨hy y h.1,h.2⟩


end RemovableSingularityLean.OneSidedCurvature
