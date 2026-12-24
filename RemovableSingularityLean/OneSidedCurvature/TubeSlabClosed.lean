/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabWhole
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabCount
import RemovableSingularityLean.OneSidedCurvature.TubeSlabUnique
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose

/-!
# Closedness of the union of complete sections above a disk

Distinct sections over a disk have disjoint images by uniqueness.
Each image above the closed half disk has a common positive area
lower bound. Hence only finitely many sections occur, and their
graphs form a relatively closed set above the open disk.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure E3

variable {G : Set E3} {P : E3 → Plane} {p : Plane} {R : ℝ}

private theorem tube_slab_finite {A : Set E3} {u : E3 → Plane → E3}
    (hP : LipschitzWith 1 P)
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hR : 0 < R) (hμ : μ G < ⊤)
    (he : ∀ q ∈ A, u q p = q) (hc : ∀ q ∈ A, ContinuousOn (u q) (ball p R))
    (hm : ∀ q ∈ A, ∀ y ∈ ball p R, u q y ∈ G ∧ P (u q y) = y) :
    A.Finite := by
  let K := fun q => u q '' closedBall p (R / 2)
  have hs : closedBall p (R / 2) ⊆ ball p R := closedBall_subset_ball (half_lt_self hR)
  have hK : ∀ q ∈ A, IsCompact (K q) ∧ K q ⊆ G ∧ ∃ z, ball z (R / 2) ⊆ P '' K q := by
    intro q hq
    refine ⟨(isCompact_closedBall _ _).image_of_continuousOn ((hc q hq).mono hs),
      image_subset_iff.mpr (fun y hy => (hm q hq y (hs hy)).1), p, ?_⟩
    intro y hy
    have hy' := ball_subset_closedBall hy
    exact ⟨u q y, mem_image_of_mem _ hy', (hm q hq y (hs hy')).2⟩
  have hd : A.PairwiseDisjoint K := by
    intro q hq b hb hne
    refine disjoint_left.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hz'⟩
    have hzy : z = y := (hm b hb z (hs hz)).2.symm.trans
      ((congrArg P hz').trans (hm q hq y (hs hy)).2)
    subst z
    have h := tube_slab_unique hloc (convex_ball p R) (hc q hq) (hc b hb)
      (hm q hq) (hm b hb) (hs hy) hz'.symm
    exact hne ((he q hq).symm.trans ((h (mem_ball_self hR)).trans (he b hb)))
  obtain ⟨c, hc', hcount⟩ := tube_slab_count
  have hc₀ := ENNReal.ofReal_pos.mpr (mul_pos hc' (pow_pos (half_pos hR) 2))
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hc₀.ne' hμ.ne
  by_contra hA
  obtain ⟨B, hB, hfin, hcard⟩ := Set.Infinite.exists_subset_ncard_eq hA n
  have h := hcount hP (half_pos hR) hK hd hfin.toFinset (by simpa only [Finite.coe_toFinset])
  rw [← ncard_eq_toFinset_card B hfin, hcard] at h
  exact hn.not_ge h

theorem tube_slab_closed (hp : Continuous P) (hP : LipschitzWith 1 P)
    (hloc : ∀ q ∈ G, ∃ g : Plane → E3, ∀ᶠ z in 𝓝[G] q, g (P z) = z)
    (hR : 0 < R) (hμ : μ G < ⊤) :
    let D := ball p R
    {q ∈ tubeSlabWhole G P D | P q = p}.Finite ∧
      ∀ x, P x ∈ D → x ∉ tubeSlabWhole G P D → (tubeSlabWhole G P D)ᶜ ∈ 𝓝 x := by
  intro D
  let A := {q ∈ tubeSlabWhole G P D | P q = p}
  have hsec : ∀ q ∈ A, ∃ u : Plane → E3, u p = q ∧ ContinuousOn u D ∧
      ∀ y ∈ D, u y ∈ G ∧ P (u y) = y := by
    rintro q ⟨⟨_, u, he, hu, hm⟩, hq⟩
    exact ⟨u, hq ▸ he, hu, hm⟩
  choose! u he hc hm using hsec
  have hA := tube_slab_finite hP hloc hR hμ he hc hm
  refine ⟨hA, ?_⟩
  intro x hx hn
  have hne : ∀ᶠ z in 𝓝 x, ∀ q ∈ A, u q (P z) ≠ z := by
    refine (eventually_all_finite hA).mpr fun q hq => ?_
    have ht : ContinuousAt (u q ∘ P) x :=
      ((hc q hq).continuousAt (isOpen_ball.mem_nhds hx)).comp hp.continuousAt
    exact (ht.ne_iff_eventually_ne continuousAt_id).mp
      (fun heq => hn ⟨hx, u q, heq, hc q hq, hm q hq⟩)
  filter_upwards [hne] with z hz
  rintro ⟨hz', v, hv, hcv, hmv⟩
  have hpD : p ∈ D := mem_ball_self hR
  have hvp : v p ∈ A := by
    have hpv := (hmv p hpD).2
    exact ⟨⟨hpv.symm ▸ hpD, v, by rw [hpv], hcv, hmv⟩, hpv⟩
  have h := tube_slab_unique hloc (convex_ball p R) (hc _ hvp) hcv (hm _ hvp) hmv hpD (he _ hvp)
  exact hz _ hvp ((h hz').trans hv)

end RemovableSingularityLean.OneSidedCurvature
