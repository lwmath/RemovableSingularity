/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnSum
public import RemovableSingularityLean.LocalGeometry.TangentScale
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Graph disks for averaging and counting

§5. The same compact curvature window supplies
a disk at sixteen times the covering radius and a larger disk
containing all centers whose averaging patches meet at one point.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature
open scoped ENNReal NNReal RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "D" => intrinsicEDist

variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T : E3 → ℝ → ℝ}

theorem flux_weight_disk (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T) {p : E3} (hp : p ∈ S ∩ V)
    {R : ℝ} (hR : 0 < R) (hmax : R ≤ 1024 * (fluxRadius S P d k p / 1048576)) :
    ∃ (i : Plane →ₗᵢ[ℝ] E3) (u : Plane → ℝ) (C : ℝ),
      IsTangentGraphDisk S p i (gapBaseNormal S p p) u R C := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hrad,_⟩ := hsel
  obtain ⟨_,hone,_,hc,hsub,ha,_⟩ := (hrad (1/4) ⟨by norm_num,le_rfl⟩).2 p hp
  have he : 256 * R ≤ 1 / 4 * fluxRadius S P d k p := by linarith only [hmax]
  have hL : 256 * R ≤ 1 := he.trans hone
  obtain ⟨i,u,h⟩ := exists_uniform_tangent_disk hs hp.1 hc
    (hsub.trans inter_subset_left) (by positivity : 0 < 256 * R) hL (by norm_num : (0:ℝ) ≤ 1)
    (fun q hq hq' => subset_closure ⟨hq,hq'.trans_le (ENNReal.ofReal_le_ofReal he)⟩)
    (fun q hq hq' => (mul_le_mul_of_nonneg_right he (RemovalCriteria.gapBaseCurvature_nonneg S q)).trans
      (ha q hq (hq'.le.trans (ENNReal.ofReal_le_ofReal he))))
  rw [show tangentFraction 1 * (256 * R) = R by unfold tangentFraction; ring] at h
  exact ⟨i,u,_,h⟩

end RemovableSingularityLean.IntrinsicFlux
