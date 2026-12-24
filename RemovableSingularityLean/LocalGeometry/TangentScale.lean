/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform choice of the tangent disk

§2. On a ball of radius ℓ with ℓ|A| bounded by C, take a disk
of radius ℓ / (128(C+1)). The same radius controls the velocity disk.
Only the geometric C² estimates are used here.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

variable {i : Plane →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] Plane} {m : Space}

variable {F : Plane → Space} {a : Plane}

variable {u : Plane → ℝ}

/-- The fraction of the original radius used for both disks. -/
@[expose] noncomputable def tangentFraction (C : ℝ) : ℝ := 1 / (128 * (C + 1))

theorem tangentFraction_pos (hc : 0 ≤ C) : 0 < tangentFraction C := by
  unfold tangentFraction
  positivity

theorem tangentFraction_small (hc : 0 ≤ C) (hl : 0 < L) (hl' : L ≤ 1) :
    4 * (tangentFraction C * L) ≤ L ∧
    (C / L + 1) * (4 * (tangentFraction C * L)) ≤ 1 / 32 ∧
    tangentFraction C * L * (8 * (C / L)) ≤ 1 / 4 := by
  unfold tangentFraction
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    linarith

theorem exists_uniform_tangent_disk (hS : embedded_surface S) (hx : x ∈ S)
    (hk : IsCompact K) (hKS : K ⊆ S) (hl : 0 < L) (hl' : L ≤ 1) (hc : 0 ≤ C)
    (hi : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal L → q ∈ K)
    (ha : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal L → L * gapBaseCurvature S q ≤ C) :
    ∃ (i : Plane →ₗᵢ[ℝ] Space) (u : Plane → ℝ),
      IsTangentGraphDisk S x i (gapBaseNormal S x x) u (tangentFraction C * L) (8 * (C / L)) := by
  obtain ⟨hsub, hsmall, _⟩ := tangentFraction_small hc hl hl'
  have hr := tangentFraction_pos hc
  have hm := ENNReal.ofReal_le_ofReal hsub
  have h := exists_tangent_disk_of_small_curvature hS hx hk hKS
    (R := 4 * (tangentFraction C * L)) (by positivity)
    (fun q hq h' => hi q hq (h'.trans_le hm)) (div_nonneg hc hl.le)
    (fun q hq h' => (le_div_iff₀' hl).mpr (ha q hq (h'.trans_le hm))) hsmall
  rwa [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at h

/-- Every path of length strictly less than the graph radius stays
on this same sheet, even if other sheets are extrinsically nearby. -/
theorem IsTangentGraphDisk.path_subset (h : IsTangentGraphDisk S x i n u R C)
    {p : Path x y} (hp : range p ⊆ S) (hlen : eVariationOn p.extend (Icc 0 1) < ENNReal.ofReal R) :
    range p ⊆ tangentGraph x i n u '' ball 0 R := by
  obtain ⟨_, _, _, _, _, _, _, P, _, _, _, hshort⟩ := h
  intro q hq
  have he := (intrinsicEDist_le_path_variation hp q hq).trans_lt hlen
  exact ⟨P q - P x, hshort q (hp hq) he⟩

theorem IsTangentGraphDisk.injOn (h : IsTangentGraphDisk S x i n u R C) :
    InjOn (tangentGraph x i n u) (ball 0 R) := by
  obtain ⟨_, _, _, _, _, _, _, P, _, _, hproj, _⟩ := h
  intro a ha b hb he
  exact (hproj a ha).2.1.symm.trans ((congrArg (fun q => P q - P x) he).trans (hproj b hb).2.1)

end RemovableSingularityLean.LocalGeometry
