/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Ring

/-!
# Compact window for a rescaled disk

§4. Clip the compact set by the closed disk of projected
radius ρ(R + b). Its ρb-thickening remains strictly inside the
projected disk of radius ρ(R + 3b).
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem tube_rank_radius {J : Set E3} {P : E3 → Plane} {p : Plane} {R b ρ : ℝ}
    (hp : LipschitzWith 1 P) (hρ : 0 < ρ) (hb : 0 < b)
    (hj : ∀ y ∈ J, dist (P y) p ≤ ρ * R + ρ * b) {x : E3}
    (hx : x ∈ cthickening (ρ * b) J) : dist (P x) p < ρ * (R + 3 * b) := by
  have ht := mul_pos hρ hb
  have hlt : ρ * b < 2 * (ρ * b) := lt_mul_of_one_lt_left ht one_lt_two
  have hnear : x ∈ thickening (2 * (ρ * b)) J :=
    cthickening_subset_thickening' (ht.trans hlt) hlt J hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hnear
  have hd := hp.dist_le_mul x y
  rw [NNReal.coe_one,one_mul] at hd
  refine (dist_triangle (P x) (P y) p).trans_lt ?_
  rw [show ρ * (R + 3 * b) = 2 * (ρ * b) + (ρ * R + ρ * b) by ring]
  exact add_lt_add_of_lt_of_le (hd.trans_lt hxy) (hj y hy)

theorem tube_rank_window {K U : Set E3} {P : E3 → Plane} {p : Plane} {R b ρ : ℝ}
    (hp : LipschitzWith 1 P) (hρ : 0 < ρ) (hb : 0 < b) (hk : IsCompact K)
    (hth : cthickening (ρ * b) K ⊆ U ∩ ball 0 (1 / 4)) :
    ∃ J : Set E3, IsCompact J ∧
      cthickening (ρ * b) J ⊆ (U ∩ P ⁻¹' ball p (ρ * (R + 3 * b))) ∩ ball 0 (1 / 4) ∧
      ∀ x ∈ K, P x ∈ ball p (ρ * R + ρ * b) → x ∈ J := by
  let J := K ∩ P ⁻¹' closedBall p (ρ * R + ρ * b)
  have hj : IsCompact J := hk.inter_right (isClosed_closedBall.preimage hp.continuous)
  have hsub := (cthickening_subset_of_subset (ρ * b) (show J ⊆ K from inter_subset_left)).trans hth
  refine ⟨J,hj,?_,?_⟩
  · intro x hx
    refine ⟨⟨(hsub hx).1,?_⟩,(hsub hx).2⟩
    change dist (P x) p < ρ * (R + 3 * b)
    have hclip : ∀ y ∈ J, dist (P y) p ≤ ρ * R + ρ * b := fun _ hy => hy.2
    exact tube_rank_radius hp hρ hb hclip hx
  intro x hx hpx
  exact ⟨hx,(mem_ball.mp hpx).le⟩

end RemovableSingularityLean.OneSidedCurvature
