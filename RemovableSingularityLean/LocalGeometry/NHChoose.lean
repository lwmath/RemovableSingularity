/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHMeet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The crossing on a fixed interior disk

§2. Use an actual normal intersection over zero to set the
scale. The smaller radius leaves room for all displaced footpoints.
No height function on the full disk is assumed.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Dual" => E →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- The signed intersection equation and uniqueness among all footpoints
in the original domain. The base can be the upper or lower graph. -/
@[expose] def nhCross (u v t : E → ℝ) (r R : ℝ) : Prop :=
  ∀ x ∈ ball (0 : E) r,
    let N := graphNormalHorizontal (D u x)
    let a := graphNormalVertical (D u x)
    ContDiffAt ℝ 1 t x ∧ x + t x • N ∈ ball 0 R ∧ u x + t x*a = v (x + t x • N) ∧
    1/2 ≤ a - D v (x + t x • N) N ∧
    (∀ s : ℝ, x + s • N ∈ ball 0 1 → u x + s*a = v (x + s • N) → s = t x) ∧
    (0 < t x ↔ u x < v x) ∧ (t x < 0 ↔ v x < u x)

theorem nh_choose {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 1) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {u v : E → ℝ} {s : ℝ},
      (∀ x ∈ ball 0 1, ContDiffAt ℝ 2 u x) → (∀ x ∈ ball 0 1, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ ball 0 1, ‖D u x‖ ≤ 1/4) → (∀ x ∈ ball 0 1, ‖D v x‖ ≤ 1/4) →
      (0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : E) 1) →
      u 0 + s * graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ δ →
      (∀ x ∈ ball 0 r, |v x-u x| ≤ B * |v 0-u 0| ∧ |v 0-u 0| ≤ B * |v x-u x|) →
      ∃ t : E → ℝ, t 0 = s ∧ nhCross u v t r R ∧
        ∀ x ∈ ball 0 r, ‖t x‖ ≤ 4*B*|s| ∧ |s| ≤ 4*B*|t x| := by
  let δ := min 1 ((R-r)/(16*B))
  refine ⟨δ,lt_min one_pos (div_pos (sub_pos.mpr hrR) (by positivity)), min_le_left ..,?_⟩
  intro u v s hu hv hdu hdv hz he hs hw
  have hb := nh_vertical_gap hv hdv (mem_ball_self one_pos) hz he
  have hsmall := (le_div_iff₀ (by positivity : 0 < 16*B)).mp (hs.trans (min_le_right ..))
  have hg (x) (hx : x ∈ ball (0 : E) r) : |v x-u x| ≤ 2*B*|s| :=
    (hw x hx).1.trans ((mul_le_mul_of_nonneg_left hb hB.le).trans_eq (by ring))
  obtain ⟨t,ht⟩ := nh_meet (hrR.trans hR) hu hv hdu hdv
    (fun x hx => (hg x hx).trans (by linarith only [hsmall,hR]))
  have h₀ := ht 0 (mem_ball_self hr)
  have heq := (h₀.2.2.2.2.2.2.1 s hz he).symm
  have htx (x) (hx : x ∈ ball 0 r) : |t x| ≤ 4*B*|s| :=
    (ht x hx).2.2.2.1.trans (by linarith only [hg x hx])
  refine ⟨t,heq,?_,?_⟩
  · intro x hx N a
    obtain ⟨hc,_,he',_,_,hh,huniq,hl,hu',_⟩ := ht x hx
    refine ⟨hc,mem_ball_zero_iff.mpr ((norm_add_le ..).trans_lt ?_),he',hh,huniq,hl,hu'⟩
    rw [norm_smul,Real.norm_eq_abs]
    have hn : ‖N‖ ≤ 1 := (nh_normal_bounds _).1
    linarith only [mem_ball_zero_iff.mp hx, hsmall, hrR, htx x hx,
      mul_le_of_le_one_right (abs_nonneg (t x)) hn]
  · intro x hx
    refine ⟨by rw [Real.norm_eq_abs]; exact htx x hx,?_⟩
    have hu' := h₀.2.2.2.1
    rw [heq] at hu'
    have hh := (hw x hx).2.trans (mul_le_mul_of_nonneg_left (ht x hx).2.2.2.2.1 hB.le)
    linarith only [hu',hh]

end RemovableSingularityLean.LocalGeometry
