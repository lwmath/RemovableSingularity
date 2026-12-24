/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRayMeasurable
public import RemovableSingularityLean.OneSidedCurvature.TubeRayFubini
public import RemovableSingularityLean.OneSidedCurvature.MassAreaCell
import RemovableSingularityLean.OneSidedCurvature.MassJacobi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-height area on one polar cell

§4. A minimizing polar domain covers the cell up to
a null set. The angular integral of the constant term costs one
multiple of the squared radius per center. The other term uses the
energy of the cell itself.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


theorem tube_ray_cell {S M : Set E3} {H f D : E3 → ℝ} {C t R η : ℝ}
    {P : Q → E3} {J : Set Q} {j : Q → ℝ}
    (ht : 0 < t) (hR : 2 ≤ R) (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1)
    (hC : 0 ≤ C) (hshort : C * (R * t) ^ 2 ≤ 1 / 8)
    (hS : embedded_surface S) (hf : ContinuousOn f S)
    (hreg : ∀ y ∈ S, ContDiffAt ℝ 1 H y)
    (hb : ∀ y ∈ S, f y ∈ Icc (0 : ℝ) 1 ∧ ‖gapBaseGradient S H y‖ ≤ 2 * f y)
    (hd : Measurable (S.domRestrict D)) (hm : M ⊆ S) (hM : MeasurableSet M)
    (hcov : μ (M \ P '' J) = 0) (ho : IsSigmaCompact J) (hin : InjOn P J)
    (hdata : ∀ q ∈ J,
      let γ := fun u => P (u,q.2)
      let b := fun u => j (u,q.2)
      q.1 ∈ Ioc 0 (R * t) ∧ q.2 ∈ Ioc (-Real.pi) Real.pi ∧
      (P q ∈ M → ∀ u ∈ Ioc 0 q.1, (u,q.2) ∈ J ∧ γ u ∈ M) ∧
      ∃ d K : ℝ → ℝ, b 0 = 0 ∧ d 0 = 1 ∧ ContinuousOn K (Icc 0 q.1) ∧
        ∀ u ∈ Icc 0 q.1, HasDerivAt b (d u) u ∧ HasDerivAt d (-K u * b u) u ∧
          K u ≤ C ∧ -K u ≤ 2 * D (γ u) ^ 2 + C ∧ ContDiffAt ℝ 1 γ u ∧
          (∀ᶠ v in 𝓝 u, γ v ∈ S) ∧ ‖deriv γ u‖ = 1)
    (hg : ∀ q ∈ J, let L := fderiv ℝ P q
      ContDiffAt ℝ 1 P q ∧ ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
        ⟪L (0,1), L (0,1)⟫ = j q ^ 2) :
    (∫⁻ y in M, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
      E ((R * t) ^ 2) * (E svAreaFactor * E (8 * Real.pi) +
        E ((4 + 1024 * Real.exp 1) * (1 + Real.log R)) *
          ∫⁻ y in M, tubeRayEnergy H f D t η y ∂μ) := by
  let A := J ∩ P ⁻¹' M
  let W := fun q => (if H (P q) < 2 * t then (1 : ℝ≥0∞) else 0) * E (j q)
  let G := fun q => tubeRayEnergy H f D t η (P q) * E (j q)
  let B := E ((4 + 1024 * Real.exp 1) * (1 + Real.log R))
  have hr : 0 < R := by linarith
  have hj (q) (hq : q ∈ J) : 0 < j q := by
    obtain ⟨hl,_,_,d,K,hzero,hone,_,h⟩ := hdata q hq
    have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.1.le hl.2 2) hC).trans hshort
    exact (half_pos hl.1).trans_le (mass_jacobi_lower hzero hone (fun _ hu => (h _ hu).1)
      (fun _ hu => (h _ hu).2.1) hC (fun _ hu => (h _ hu).2.2.1) hs _ (right_mem_Icc.mpr hl.1.le))
  have hjc : ContinuousOn j J := by
    have hu : ContinuousOn (fun q => ‖fderiv ℝ P q (0,1)‖) J :=
      fun q h => (((hg q h).1.continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).norm.continuousWithinAt
    refine hu.congr fun q h => ?_
    have he := (hg q h).2.2.2
    rw [real_inner_self_eq_norm_sq] at he
    exact ((sq_eq_sq₀ (norm_nonneg _) (hj q h).le).mp he).symm
  have hJ : MeasurableSet J := by
    obtain ⟨K,hK,hKs⟩ := ho
    rw [← hKs]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hp := fun q h => (hg q h).1
  obtain ⟨hA,hW,hG⟩ := tube_ray_measurable t hm hM hη.1
    (fun y hy => (hreg y hy).continuousAt.continuousWithinAt) hf hd hJ
    (fun q h => (hp q h).continuousAt.continuousWithinAt) hjc
  have hi : (∫⁻ q in A, W q) ≤ E ((R * t) ^ 2) * (E (8 * Real.pi) + B * ∫⁻ q in A, G q) := by
    refine tube_ray_fubini (by positivity) hA hW hG ?_
    intro q hq
    obtain ⟨hl,ha,hpre,d,K,hzero,hone,hk,h⟩ := hdata q hq.1
    refine ⟨hl,ha,?_⟩
    unfold W
    by_cases hlt : H (P q) < 2 * t
    · rw [ite_eq_left hlt,one_mul]
      exact tube_ray (γ := fun u => P (u,q.2)) (j := fun u => j (u,q.2))
        (I := {r | (r,q.2) ∈ A}) ht hR hη hsmall hl.1 hl.2 (hpre hq.2) hlt hC hshort hS hf hreg hb hzero hone hk h
    · simp [hlt]
  have he := mass_area_cell hM hcov ho hin hp hj (fun q h => (hg q h).2) hA
  rw [he,he]
  refine (mul_le_mul_right hi _).trans_eq ?_
  unfold B G A
  ring


end RemovableSingularityLean.OneSidedCurvature
