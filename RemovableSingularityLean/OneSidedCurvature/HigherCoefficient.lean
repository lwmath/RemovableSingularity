/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Differentiating the frame coefficients

§4. Keep position, normal and two frame vectors as ambient
variables. The first derivative of the positive root and the mixed trace
is bounded on all orthonormal tangent frames over the fixed half ball.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

variable {F : E3 → E3 → ℝ} {x n : E3} {e : Fin 2 → E3} {l : ℝ}

/-- The entries of B together with H₀. The product and function spaces
carry max norms, so one estimate controls each component separately. -/
@[expose] noncomputable def higherCoefficients (F : E3 → E3 → ℝ) (p : Data) :
    (Fin 2 → Fin 2 → ℝ) × ℝ :=
  (fun i j => higherRoot (frameHessian (F p.1.1) p.1.2 p.2) i j, joH F p.1)

/-- The root formula can be differentiated without an eigenvalue gap. -/
theorem higherRoot_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {P : E → Mat}
    (hc : ∀ i j, ContDiffAt ℝ 1 (fun z => P z i j) p)
    (hd : 0 < (P p).det) (ht : 0 < (P p).trace) :
    ContDiffAt ℝ 1 (fun z i j => higherRoot (P z) i j) p := by
  have hdet : ContDiffAt ℝ 1 (fun z => (P z).det) p := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have htr : ContDiffAt ℝ 1 (fun z => (P z).trace) p := by
    simp only [Matrix.trace_fin_two]
    exact (hc 0 0).add (hc 1 1)
  have hs := hdet.sqrt hd.ne'
  have hu : 0 < (P p).trace + 2 * Real.sqrt (P p).det := by positivity
  have h₂ : ContDiffAt ℝ 1 (fun z => 2 * Real.sqrt (P z).det) p := contDiffAt_const.mul hs
  have hq := ((htr.add h₂).sqrt hu.ne').inv (Real.sqrt_pos.mpr hu).ne'
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact hq.mul ((hc i j).add (hs.mul (contDiffAt_const (c := (1 : Mat) i j))))

/-- Full C¹ dependence on the ambient position, normal and frame. -/
theorem higher_coefficients_smooth (hl : 0 < l)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hell : ∀ w, ⟪n,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ D (D (F x)) n w w)
    (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) :
    ContDiffAt ℝ 1 (higherCoefficients F) ((x,n),e) := by
  obtain ⟨hs,hq⟩ := higher_frame_elliptic hg hell le_rfl he ht
  obtain ⟨hd,_,htr⟩ := higher_det_bounds hl hs hq
  let p : Data := ((x,n),e)
  let P (z : Data) := frameHessian (F z.1.1) z.1.2 z.2
  have hC : ContDiffAt ℝ 1 (fun z : Data => (joP F z.1,joH F z.1)) p :=
    (white_coefficients_smooth hg).comp p contDiffAt_fst
  have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun z : Data => z.2 i) p :=
    (contDiffAt_apply ℝ (fun _ : Fin 2 => E3) i _).comp p contDiffAt_snd
  have hc (i j) : ContDiffAt ℝ 1 (fun z => P z i j) p :=
    (hC.fst.clm_apply (hv i)).clm_apply (hv j)
  exact (higherRoot_smooth hc ((sq_pos_of_pos hl).trans_le hd) htr).prodMk hC.snd

/-- Uniform bound for all directions of variation of these coefficients. -/
theorem higher_coefficient_bound (hl : 0 < l)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ e : Fin 2 → E3,
      Orthonormal ℝ e → (∀ i, ⟪n,e i⟫ = 0) → ‖D (higherCoefficients F) ((x,n),e)‖ ≤ C := by
  let T := ((K ×ˢ sphere (0 : E3) 1) ×ˢ closedBall (0 : Fin 2 → E3) 1) ∩
    {z : Data | Orthonormal ℝ z.2} ∩ {z : Data | ∀ i, ⟪z.1.2,z.2 i⟫ = 0}
  have hv (i : Fin 2) : Continuous (fun z : Data => z.2 i) :=
    (continuous_apply i).comp continuous_snd
  have ht : IsCompact T := by
    refine ((((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod
      (isCompact_closedBall _ _)).inter_right ?_).inter_right ?_
    · simp_rw [orthonormal_iff_ite]
      rw [ofPred_forall]
      refine isClosed_iInter fun i => ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq ((hv i).inner (hv j)) continuous_const
    · rw [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq
        (continuous_fst.snd.inner (hv i)) continuous_const
  have hc : ContinuousOn (D (higherCoefficients F)) T := by
    rintro ⟨⟨x,n⟩,e⟩ ⟨⟨⟨⟨hx,hn⟩,_⟩,he⟩,hperp⟩
    have hx' : x ∈ U := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
    have hn' := mem_sphere_zero_iff_norm.mp hn
    have hg := hf x hx' n (norm_ne_zero_iff.mp (hn'.trans_ne one_ne_zero))
    exact ((higher_coefficients_smooth hl hg (hell x hx' n hn') he hperp).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  obtain ⟨L,hL⟩ := ht.exists_bound_of_continuousOn (f := D (higherCoefficients F)) hc
  refine ⟨max 1 L, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro x hx n hn e he hperp
  have hne : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (he.1 i).le
  exact (hL ((x,n),e) ⟨⟨⟨⟨hx,mem_sphere_zero_iff_norm.mpr hn⟩,
    mem_closedBall_zero_iff.mpr hne⟩,he⟩,hperp⟩).trans (le_max_right _ _)

end RemovableSingularityLean.OneSidedCurvature
