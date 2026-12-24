/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusInverse
public import RemovableSingularityLean.OneSidedCurvature.MassRadiusInter
import RemovableSingularityLean.OneSidedCurvature.TubeSlabRestrict
import RemovableSingularityLean.RemovalCriteria.PlaneWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Annular inverse moment before restricting the surface

§6. Apply stability and stationarity on the enlarged
annulus. Short paths cannot leave it from the central annulus, so
the inverse moment refers to the original surface. Properness on the
closed enlargement gives finite area.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

open RemovalCriteria

theorem mass_annulus_patch {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ δ ∈ Ioo (0:ℝ) η₀,
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ {S U : Set E3} {R : ℝ},
    let V := {x : E3 | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R}
    let W := {x : E3 | R/4 < ‖x‖ ∧ ‖x‖ < 4*R}
    embedded_surface S → proper_in S U →
    stationary F S U → stable F S U →
    (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧ ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
    0 < R → R ≤ ρ → {x : E3 | R/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4*R} ⊆ U →
    (∫⁻ x in S ∩ V, E (relativeCurvatureRadius S x ^ (-(2 + δ))) ∂μ) ≤ E C * μ (S ∩ W) ∧
      E C * μ (S ∩ W) < ⊤ := by
  obtain ⟨η,hη,hη',h⟩ := mass_annulus_inverse hl hb hh hf hell
  refine ⟨η,hη,hη',?_⟩
  intro δ hδ
  obtain ⟨C,ρ,hC,hρ,hbound⟩ := h δ hδ
  refine ⟨C,min ρ (1/16),hC,by positivity,?_⟩
  intro S U R V W hs hp hstat hstable hor hr hr' hsub
  let K := {x : E3 | R/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4*R}
  have hwk : W ⊆ K := fun _ hx => ⟨hx.1.le,hx.2.le⟩
  have hw : IsOpen W := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hk : IsCompact K := by
    refine (isCompact_closedBall (0:E3) (4*R)).of_isClosed_subset ?_
      (fun x hx => mem_closedBall_zero_iff.mpr hx.2)
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hw' : W ⊆ closedBall 0 (1/2) := by
    intro x hx
    exact mem_closedBall_zero_iff.mpr (by linarith only [hx.2,(le_min_iff.mp hr').2])
  have hv : V ⊆ W := fun x hx =>
    ⟨by linarith only [hr,hx.1],by linarith only [hr,hx.2]⟩
  obtain ⟨hs',hp',hstat',hst',hor'⟩ := tube_slab_restrict hs hp hstat hstable hor hw
    (hwk.trans hsub) (Subset.refl (S ∩ W))
    (fun x hx => inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hx.2)))
    (fun _ hx hn => (hn hx).elim)
  have he := hbound hs' hp' hw hw' hstat' hst' hor' hr (le_min_iff.mp hr').1 (Subset.refl W)
  rw [inter_assoc,inter_eq_self_of_subset_right hv,inter_assoc,inter_self] at he
  constructor
  · refine le_trans (setLIntegral_congr_fun ((measurableSet_gap_surface hs).inter
      ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const))) ?_).le he
    intro x hx
    have hx₀ : R ≤ ‖x‖ := hx.2.1
    have hx₁ : ‖x‖ ≤ 2*R := hx.2.2
    have hball : ball x (‖x‖ / 100) ⊆ W := by
      intro y hy
      have hy' := mem_ball.mp hy
      rw [dist_eq_norm] at hy'
      have h := abs_le.mp (abs_norm_sub_norm_le y x)
      exact ⟨by linarith only [hy',h.1,hx₀,hr],by linarith only [hy',h.2,hx₁,hr]⟩
    simp only [relativeCurvatureRadius,cappedRadius_inter hs hw hball]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono (inter_subset_inter_right S hwk)).trans_lt ?_)
  refine finite_area_of_compact_c1 ?_ (hp.isCompact_inter hk hsub) inter_subset_left
  intro x hx
  obtain ⟨f,hf⟩ := hs x hx
  exact ⟨f,hf.1.of_le (by norm_num),hf.2⟩

end RemovableSingularityLean.OneSidedCurvature
