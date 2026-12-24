/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherCoefficient
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.RemovalCriteria.WhiteData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A common derivative bound for the moving-frame coefficients

§4. Factor the coefficients through the ambient
vertical Hessian, mixed trace and two frame vectors. The determinant
and trace stay above fixed positive thresholds on these data.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set LocalGeometry RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Form" => E3 →L[ℝ] E3 →L[ℝ] ℝ
local notation "Data" => (Form × ℝ) × (Fin 2 → E3)
local notation "Src" => (E3 × E3) × (Fin 2 → E3)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "U" => ball (0 : E3) 1

noncomputable local instance : NormedAddCommGroup Form := inferInstance
noncomputable local instance : NormedSpace ℝ Form := inferInstance
noncomputable local instance : NormedAddCommGroup Data := inferInstance
noncomputable local instance : NormedSpace ℝ Data := inferInstance

private noncomputable def higherAmbientMatrix (p : Data) : Mat :=
  Matrix.of fun i j => p.1.1 (p.2 i) (p.2 j)

private noncomputable def higherAmbientRoot (p : Data) : (Fin 2 → Fin 2 → ℝ) × ℝ :=
  (fun i j => higherRoot (higherAmbientMatrix p) i j,p.1.2)

private theorem higher_ambient_bound {l : ℝ} (hl : 0 < l) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Data, ‖p‖ ≤ R → l ^ 2 ≤ (higherAmbientMatrix p).det →
      2 * l ≤ (higherAmbientMatrix p).trace →
        DifferentiableAt ℝ higherAmbientRoot p ∧ ‖D higherAmbientRoot p‖ ≤ C := by
  let : ProperSpace Form := FiniteDimensional.proper ℝ Form
  let T := closedBall (0 : Data) R ∩
    {p : Data | l ^ 2 ≤ (higherAmbientMatrix p).det ∧ 2 * l ≤ (higherAmbientMatrix p).trace}
  have he (i : Fin 2) : ContDiff ℝ 1 (fun p : Data => p.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin 2 => E3) i).comp contDiff_snd
  have ha : ContDiff ℝ 1 (fun p : Data => p.1.1) := contDiff_fst.fst
  have hm (i j) : ContDiff ℝ 1 (fun p => higherAmbientMatrix p i j) :=
    (ha.clm_apply (he i)).clm_apply (he j)
  have hc : IsCompact T := by
    refine (isCompact_closedBall _ _).inter_right ?_
    have hd : Continuous (fun p => (higherAmbientMatrix p).det) := by
      simp only [Matrix.det_fin_two]
      exact ((hm 0 0).continuous.mul (hm 1 1).continuous).sub
        ((hm 0 1).continuous.mul (hm 1 0).continuous)
    have ht : Continuous (fun p => (higherAmbientMatrix p).trace) := by
      simp only [Matrix.trace_fin_two]
      exact (hm 0 0).continuous.add (hm 1 1).continuous
    exact (isClosed_le continuous_const hd).inter (isClosed_le continuous_const ht)
  have hs : ∀ p ∈ T, ContDiffAt ℝ 1 higherAmbientRoot p := by
    intro p hp
    exact (higherRoot_smooth (P := higherAmbientMatrix) (fun i j => (hm i j).contDiffAt)
      ((sq_pos_of_pos hl).trans_le hp.2.1) ((by positivity : 0 < 2 * l).trans_le hp.2.2)).prodMk
        contDiffAt_fst.snd
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := D higherAmbientRoot)
    (fun p hp => ((hs p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  refine ⟨max 1 C,one_pos.trans_le (le_max_left _ _),?_⟩
  intro p h₁ h₂ h₃
  have hm : dist p 0 = ‖p‖ := dist_zero_right p
  have hp : p ∈ T := ⟨hm.trans_le h₁,h₂,h₃⟩
  exact ⟨(hs p hp).differentiableAt one_ne_zero,(hC p hp).trans (le_max_right _ _)⟩

theorem higher_coefficient_bound_uniform {l R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F R →
    ∀ x ∈ K, ∀ n : E3, ‖n‖ = 1 → ∀ e : Fin 2 → E3,
      Orthonormal ℝ e → (∀ i, ⟪n,e i⟫ = 0) → ‖D (higherCoefficients F) ((x,n),e)‖ ≤ C := by
  let L := max (3 * R) 1
  obtain ⟨C,hC,h⟩ := higher_ambient_bound hl L
  refine ⟨C * L,by unfold L; positivity,?_⟩
  intro F hf hell hjet x hx n hn e he ht
  have hx' : x ∈ U := closedBall_subset_ball (by norm_num) hx
  have hg := hf x hx' n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  obtain ⟨_,h₂,h₃⟩ := hjet x hx n (by rw [hn]; constructor <;> norm_num)
  have hp : ‖joP F (x,n)‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound _ hR.le fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hg h₂ a b
  have hd : ‖D (joP F) (x,n)‖ ≤ R := by
    refine ContinuousLinearMap.opNorm_le_bound _ hR.le fun d =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [Real.norm_eq_abs]
    exact joP_deriv_bound hg h₃ d a b
  have hd' : ‖D (joH F) (x,n)‖ ≤ 3 * R := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    rw [Real.norm_eq_abs, mul_assoc]
    exact joH_deriv_bound hg h₃ d
  let G := fun p : Src => ((joP F p.1,joH F p.1),p.2)
  let p := ((x,n),e)
  have hL : R ≤ L := (show R ≤ 3 * R by linarith).trans (le_max_left _ _)
  have hG : ‖G p‖ ≤ L := by
    have hh : ‖joH F (x,n)‖ ≤ 3 * R := (Real.norm_eq_abs _).trans_le (joH_bound hg h₂)
    have hne : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (he.1 i).le
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le (max_le (hp.trans hL) (hh.trans (le_max_left _ _))) (hne.trans (le_max_right _ _))
  obtain ⟨hs,hq⟩ := higher_frame_elliptic hg (hell x hx' n hn) hp he ht
  have htr : 2 * l ≤ (higherAmbientMatrix (G p)).trace := by
    let P := frameHessian (F x) n e
    have h₀ : l ≤ P 0 0 := by simpa [frameQuadratic] using (hq 1 0).1
    have h₁ : l ≤ P 1 1 := by simpa [frameQuadratic] using (hq 0 1).1
    change 2 * l ≤ P.trace
    rw [Matrix.trace_fin_two]
    linarith
  obtain ⟨ha,hb⟩ := h (G p) hG (higher_det_bounds hl hs hq).1 htr
  have hc := white_coefficients_smooth hg
  have hP : DifferentiableAt ℝ (joP F) (x,n) := hc.fst.differentiableAt one_ne_zero
  have hH : DifferentiableAt ℝ (joH F) (x,n) := hc.snd.differentiableAt one_ne_zero
  have hA := (hP.hasFDerivAt.prodMk hH.hasFDerivAt).comp p
    (ContinuousLinearMap.fst ℝ (E3 × E3) (Fin 2 → E3)).hasFDerivAt
  have hB := hA.prodMk (ContinuousLinearMap.snd ℝ (E3 × E3) (Fin 2 → E3)).hasFDerivAt
  change ‖D (higherAmbientRoot ∘ G) p‖ ≤ _
  rw [(ha.hasFDerivAt.comp p hB).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hb ?_ (norm_nonneg _) hC.le)
  rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  refine max_le ?_ ((ContinuousLinearMap.norm_snd_le _ _ _).trans (le_max_right _ _))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ _ _)).trans ?_)
  rw [ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le (hd.trans hL) (hd'.trans (le_max_left _ _))

end RemovableSingularityLean.OneSidedCurvature
