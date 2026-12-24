/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandGraphFoot
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalDirection
public import RemovableSingularityLean.OneSidedCurvature.TubeAmbientDisk
public import RemovableSingularityLean.OneSidedCurvature.TubeBandCore
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A single chart normal on the initial intrinsic disk
-/

public section

namespace RemovableSingularityLean.Weights

open OrderedLine Filter Real Set Metric MeasureTheory
open scoped Topology Interval

local notation "Form" => E3 →L[ℝ] ℝ
local notation "I₀" => Icc (1/4:ℝ) (3/4)
open LocalGeometry OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace
open scoped NNReal ContDiff

variable {x z : E3} {s : Finset ℝ} {a : ℝ → E3 → ℝ} {T : ℝ}
  {S : Set E3} {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {p n : E3 → E3}

variable {X : ℝ → E3} {v : E3} {t θ B ℓ : ℝ} {W : E3 → ℝ}
local notation "I" => Set.Icc (0:ℝ) 1

local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "r₀" => cappedRadius S (‖X 0‖ / 100) (X 0)

open NormedSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => ball (0:Plane) (1/2)

theorem band_graph_axis {c e : E3} {j : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {b : ℝ} {w : Plane}
    (hs : embedded_surface S) (hb : 0 < b) (he : ‖e‖ = 1)
    (hj : ∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, j z = v) (hu : tubeWallUnit S c e b j u)
    (hw : w ∈ D) (hx : c + b • (j w + u w • e) = x) :
    let q := bandGraphCoord j c b
    let N := fun y => normalize (e - j (gradient u (q y)))
    q x = w ∧ ContDiffAt ℝ 1 q x ∧ ContDiffAt ℝ 1 N x ∧
    ∀ᶠ y in 𝓝[S] x, q y ∈ D ∧ c + b • (j (q y) + u (q y) • e) = y ∧
      (N y = gapBaseNormal S y y ∨ N y = -gapBaseNormal S y y) := by
  intro q N
  have hq : q x = w := by rw [← hx]; exact band_graph_coord hb hj _ _ _
  have hc : ContDiffAt ℝ 1 q x :=
    (j.toContinuousLinearMap.adjoint.contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const)).const_smul b⁻¹
  have hw' : w ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hw
  have hg : ContDiffAt ℝ 1 (gradient u) (q x) := by
    rw [hq]
    exact (toDual ℝ Plane).symm.toContinuousLinearMap.contDiff.contDiffAt.comp w
      ((hu.1 w hw').fderiv_right (m := 1) le_rfl)
  let m := fun y => e - j (gradient u (q y))
  have hm : ContDiffAt ℝ 1 m x := contDiffAt_const.sub
    (j.toContinuousLinearMap.contDiff.contDiffAt.comp x (hg.comp x hc))
  have hpos : 0 < ‖m x‖ := by
    unfold m
    rw [hq]
    exact zero_lt_one.trans_le (tube_normal_direction hs hb he hj hu hw').1
  refine ⟨hq,hc,((hm.norm ℝ (norm_pos_iff.mp hpos)).inv hpos.ne').smul hm,?_⟩
  let g := fun z => c + b • (j z + u z • e)
  have hopen : g '' ball 0 1 ∈ 𝓝[S] x := by rw [← hx]; exact (hu.2.2 _ hw').2
  have hD : q x ∈ D := by rwa [hq]
  filter_upwards [hopen,mem_nhdsWithin_of_mem_nhds (hc.continuousAt (isOpen_ball.mem_nhds hD))]
    with y hy hy'
  obtain ⟨r,hr,rfl⟩ := hy
  have hr' : q (g r) = r := band_graph_coord hb hj _ _ _
  refine ⟨hy',by rw [hr'],?_⟩
  unfold N
  rw [hr']
  exact (tube_normal_direction hs hb he hj hu hr).2.2


end RemovableSingularityLean.Weights
