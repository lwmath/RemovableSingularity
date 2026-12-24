/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassCenter
import RemovableSingularityLean.OneSidedCurvature.MassPacking
import Mathlib.Order.Zorn
import Mathlib.Order.Preorder.PairwiseChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separated curvature centers for the weighted mass estimate

§4. The selected centers have controlled intrinsic neighborhoods.
A maximal separated subfamily covers the small-radius set at twice the
separation scale. The smaller curvature balls are strictly closer to
their own center than to every other center, including when distances
between components are infinite.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry
open scoped ENNReal

variable {S U V K : Set E3} {d t : ℝ}

local notation "κ" => gapBaseCurvature S

private theorem mass_separated {A : Set E3} (ha : A ⊆ S) (ht : 0 < t) :
    ∃ C ⊆ A, (C.Pairwise fun x y => ENNReal.ofReal t ≤ intrinsicEDist S x y) ∧
      ∀ x ∈ A, ∃ z ∈ C, intrinsicEDist S x z < ENNReal.ofReal t := by
  let F : Set (Set E3) := {C | C ⊆ A ∧
    C.Pairwise fun x y => ENNReal.ofReal t ≤ intrinsicEDist S x y}
  obtain ⟨C,hC,hmax⟩ := zorn_subset F (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset (fun a h => (hc h).1),?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    exact hch.pairwise_sUnion.mpr fun _ h => (hc h).2)
  refine ⟨C,hC.1,hC.2,?_⟩
  intro x hx
  by_contra! hno
  have hins : insert x C ∈ F := by
    refine ⟨insert_subset hx hC.1,hC.2.insert ?_⟩
    intro y hy _
    exact ⟨hno y hy, by rw [intrinsicEDist_comm]; exact hno y hy⟩
  have hxc := hmax hins (subset_insert x C) (mem_insert x C)
  exact (not_lt.mpr (hno x hxc)) (by
    rw [intrinsicEDist_self (ha hx)]
    exact ENNReal.ofReal_pos.mpr ht)

theorem mass_center_cover (hs : embedded_surface S) (hp : proper_in S U)
    (hk : IsCompact K) (hku : K ⊆ U) (hw : ∀ x ∈ V, closedBall x (3 * t) ⊆ K)
    (ht : 0 < t) (hd : t ≤ d) (ht' : t ≤ 1 / 5) :
    ∃ C : Set E3, C.Finite ∧ C ⊆ S ∩ K ∧
      (C.Pairwise fun x y => ENNReal.ofReal t ≤ intrinsicEDist S x y) ∧
      (∀ x ∈ S ∩ V, cappedRadius S d x < t →
        ∃ z ∈ C, intrinsicEDist S x z < ENNReal.ofReal (2 * t)) ∧
      ∀ z ∈ C, 1 / (2 * t) < κ z ∧
        (∀ y ∈ S, intrinsicEDist S z y < ENNReal.ofReal (2 * t) → y ∈ K) ∧
        ∀ y ∈ S, intrinsicEDist S z y ≤ ENNReal.ofReal (1 / (8 * κ z)) →
          κ y ≤ 2 * κ z ∧ ∀ w ∈ C, w ≠ z → intrinsicEDist S z y < intrinsicEDist S w y := by
  let A := {z ∈ S ∩ K | 1 / (2 * t) < κ z ∧
    (∀ y ∈ S, intrinsicEDist S z y < ENNReal.ofReal (2 * t) → y ∈ K) ∧
    ∀ y ∈ S, intrinsicEDist S z y ≤ ENNReal.ofReal (1 / (8 * κ z)) → κ y ≤ 2 * κ z}
  obtain ⟨C,hC,hsep,hcov⟩ := mass_separated (A := A) (S := S) (fun _ hz => hz.1.1) ht
  have hCK : C ⊆ S ∩ K := fun _ hz => (hC hz).1
  refine ⟨C,mass_packing hs (hp.isCompact_inter hk hku) inter_subset_left hCK ht hsep,
    hCK,hsep,?_,?_⟩
  · intro x hx hr
    have hball := closedBall_subset_closedBall (by linarith : t ≤ 3 * t) |>.trans (hw x hx.2)
    obtain ⟨z,hz,hxz,hq,hb⟩ := mass_curvature_center hs hp hx.1 (hball.trans hku) ht hd ht' hr
    have hmem (y) (hy : intrinsicEDist S z y < ENNReal.ofReal (2 * t)) : y ∈ K := by
      apply hw x hx.2
      rw [mem_closedBall, dist_comm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist]
      refine (edist_le_intrinsicEDist S x y).trans ((intrinsicEDist_triangle S x z y).trans ?_)
      rw [show 3 * t = t + 2 * t by ring, ENNReal.ofReal_add ht.le (by positivity)]
      exact add_le_add hxz.le hy.le
    have hzK := hmem z (by rw [intrinsicEDist_self hz]; exact ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨w,hw',hzw⟩ := hcov z ⟨⟨hz,hzK⟩,hq,fun y _ => hmem y,hb⟩
    refine ⟨w,hw',(intrinsicEDist_triangle S x z w).trans_lt ?_⟩
    rw [two_mul, ENNReal.ofReal_add ht.le ht.le]
    exact ENNReal.add_lt_add hxz hzw
  intro z hz
  obtain ⟨_,hq,hK,hb⟩ := hC hz
  refine ⟨hq,hK,?_⟩
  intro y hy hzy
  refine ⟨hb y hy hzy,?_⟩
  intro w hw' hwz
  have hq₀ : 0 < κ z := lt_trans (by positivity) hq
  have hsmall : 1 / (8 * κ z) < t / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2 * t)).mp hq]
  by_contra! hwz'
  have h₁ := (hsep hw' hz hwz).trans (intrinsicEDist_triangle S w y z)
  rw [intrinsicEDist_comm S y z] at h₁
  have h₂ := hzy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos ht)).mpr hsmall)
  have hc := ENNReal.add_lt_add (hwz'.trans_lt h₂) h₂
  rw [← ENNReal.ofReal_add (half_pos ht).le (half_pos ht).le, add_halves] at hc
  exact (not_lt.mpr h₁) hc

end RemovableSingularityLean.OneSidedCurvature
