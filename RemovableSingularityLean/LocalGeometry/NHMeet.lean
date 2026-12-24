/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMeetIntegral
import RemovableSingularityLean.LocalGeometry.NHMeetExists
import RemovableSingularityLean.LocalGeometry.NHMeetImplicit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Signed normal height over an interior disk

§2. Solve on both sides of the base graph,
including points of coincidence. Local solutions agree by uniqueness
throughout the region where the horizontal displacement stays in
the original chart.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "U" => ball (0 : Plane) 1
local notation "D" => fderiv ℝ
local notation "Nh" => graphNormalHorizontal
local notation "Nv" => graphNormalVertical

/-- The order of the two heights sets the sign. The average in
the height identity and the derivative at the displaced point have
the same uniform positive lower bound. -/
theorem nh_meet {u v : Plane → ℝ} {r : ℝ} (hr : r < 1)
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hv : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hdu : ∀ x ∈ U, ‖D u x‖ ≤ 1 / 4) (hdv : ∀ x ∈ U, ‖D v x‖ ≤ 1 / 4)
    (hgap : ∀ x ∈ ball 0 r, |v x - u x| ≤ (1 - r) / 8) :
    ∃ t : Plane → ℝ, ∀ x ∈ ball 0 r,
      let N := Nh (D u x)
      let a := Nv (D u x)
      ContDiffAt ℝ 1 t x ∧ x + t x • N ∈ U ∧ u x + t x * a = v (x + t x • N) ∧
      |t x| ≤ 2 * |v x - u x| ∧ |v x - u x| ≤ 2 * |t x| ∧
      1 / 2 ≤ a - D v (x + t x • N) N ∧
      (∀ s : ℝ, x + s • N ∈ U → u x + s * a = v (x + s • N) → s = t x) ∧
      (0 < t x ↔ u x < v x) ∧ (t x < 0 ↔ v x < u x) ∧
      (let b := a - ∫ τ in (0 : ℝ)..1, D v (x + (τ * t x) • N) N
       1 / 2 ≤ b ∧ b ≤ 2 ∧ t x * b = v x - u x) := by
  have hs : ball (0 : Plane) r ⊆ U := ball_subset_ball hr.le
  choose! t hm he hb using fun x (hx : x ∈ ball (0 : Plane) r) =>
    nh_meet_exists hr hx (hdu x (hs hx)) hv hdv (hgap x hx)
  refine ⟨t, ?_⟩
  intro x hx N a
  have hp := hdu x (hs hx)
  have ht := nh_vertical_transverse hp (hdv _ (hm x hx))
  have hi := nh_meet_integral (hs hx) hp hv hdv (hm x hx) (he x hx)
  refine ⟨?_, hm x hx, he x hx, hb x hx, nh_vertical_gap hv hdv (hs hx) (hm x hx) (he x hx),
    ht, fun _ hy hy' => nh_meet_unique hp hv hdv hy hy' (hm x hx) (he x hx), ?_, ?_, hi⟩
  · obtain ⟨f, hf, _, hg⟩ := nh_meet_implicit (hu x (hs hx)) (hv _ (hm x hx)) (hm x hx)
      (he x hx) ((by norm_num : (0 : ℝ) < 1 / 2).trans_le ht)
    apply hf.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hx, hg] with z hz hz'
    exact nh_meet_unique (hdu z (hs hz)) hv hdv (hm z hz) (he z hz) hz'.1 hz'.2
  · have hpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hi.1
    exact (mul_pos_iff_of_pos_right hpos).symm.trans (by rw [hi.2.2, sub_pos])
  · have hpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hi.1
    conv_rhs => rw [← sub_neg, ← hi.2.2]
    constructor
    · exact fun h => mul_neg_of_neg_of_pos h hpos
    · exact fun h => lt_of_not_ge fun h' => h.not_ge (mul_nonneg h' hpos.le)

end RemovableSingularityLean.LocalGeometry
