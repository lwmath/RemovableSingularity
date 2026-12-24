/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeField
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.LocalGeometry.LogGapNormal
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform second derivative of the height flux

§4. Factor the flux through the values and gradients at the two
normals. The quotient is smooth on a fixed compact set of these data,
since homogeneity bounds its denominator below by half the unit-normal
lower bound for F. The joint derivative bounds control the inner map.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric NormedSpace InnerProductSpace Filter Topology LocalGeometry
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "B" => ball (0 : E3) 1
local notation "Jet" => ℝ × E3
local notation "Data" => (Jet × Jet) × Jet

variable {l J₀ : ℝ}

private theorem tube_flux_fiber {F : E3 → E3 → ℝ} {x z : E3}
    (hl : 0 < l) (hJ₀ : 0 < J₀) (hb : ∀ n : E3, ‖n‖ = 1 → l ≤ F x n)
    (hh : ∀ (v : E3) (t : ℝ), F x (t • v) = |t| * F x v)
    (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,z))
    (hjet : tubeChordBounds F J₀) (hx : x ∈ K) (hz : ‖z‖ ∈ Icc (1 / 2 : ℝ) 1) :
    F x z ∈ Icc (l / 2) J₀ ∧ ‖gradient (F x) z‖ ≤ J₀ ∧ ContDiffAt ℝ 3 (F x) z ∧
      ‖D (F x) z‖ ≤ J₀ ∧ ‖D (D (F x)) z‖ ≤ J₀ ∧ ‖iteratedFDeriv ℝ 2 (D (F x)) z‖ ≤ J₀ := by
  obtain ⟨h₁,h₂,h₃⟩ := hjet x hx z hz
  have hc : ContDiffAt ℝ 3 (F x) z :=
    hg.comp (f := fun u => (x,u)) z (contDiffAt_const.prodMk contDiffAt_id)
  have he : ⟪gradient (F x) z,z⟫ = F x z := by
    rw [inner_gradient_left]
    have h := (hc.differentiableAt (by decide)).hasFDerivAt.apply_self_eq_smul_of_eventuallyEq
      (hasDerivAt_id' (1 : ℝ))
    rw [one_smul] at h
    apply h
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [hh,abs_of_pos ht,smul_eq_mul]
  have hι := (hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id z)
  have hd : ‖D (F x) z‖ ≤ J₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hJ₀.le fun v => ?_
    change ‖D (Function.uncurry F ∘ (fun u => (x,u))) z v‖ ≤ _
    rw [((hg.differentiableAt (by decide)).hasFDerivAt.comp z hι).fderiv]
    simpa [Prod.norm_def] using (D (Function.uncurry F) (x,z)).le_of_opNorm_le h₁ (0,v)
  have hgrad : ‖gradient (F x) z‖ ≤ J₀ := ((toDual ℝ E3).symm.norm_map _).trans_le hd
  refine ⟨⟨?_,?_⟩,hgrad,hc,hd,?_,?_⟩
  · have hp : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz.1
    have h := hh (normalize z) ‖z‖
    rw [norm_smul_normalize,abs_of_pos hp] at h
    rw [h,show l / 2 = 1 / 2 * l by ring]
    exact mul_le_mul hz.1 (hb _ (norm_normalize (norm_pos_iff.mp hp))) hl.le hp.le
  · rw [← he]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul hgrad hz.2 (norm_nonneg _) hJ₀.le).trans_eq (mul_one _))
  · refine ContinuousLinearMap.opNorm_le_bound _ hJ₀.le fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hJ₀.le (norm_nonneg _)) fun w => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hg h₂ v w
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  refine ContinuousLinearMap.opNorm_le_bound _ hJ₀.le fun d => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖D (joP F ∘ (fun u => (x,u))) z d v w‖ ≤ _
  rw [((joP_diff hg).hasFDerivAt.comp z hι).fderiv,Real.norm_eq_abs]
  simpa [Prod.norm_def] using joP_deriv_bound hg h₃ (0,d) v w

private theorem tube_flux_data {G : E3 → ℝ} {z : E3} (hJ₀ : 0 < J₀)
    (hg : ContDiffAt ℝ 3 G z) (h₁ : ‖D G z‖ ≤ J₀) (h₂ : ‖D (D G) z‖ ≤ J₀)
    (h₃ : ‖iteratedFDeriv ℝ 2 (D G) z‖ ≤ J₀) (p : Jet × Jet) :
    let Z := fun v => (p,G v,gradient G v)
    ContDiffAt ℝ 2 Z z ∧ ‖D Z z‖ ≤ J₀ ∧ ‖D (D Z) z‖ ≤ J₀ := by
  intro Z
  have hc : ContDiffAt ℝ 2 G z := hg.of_le (by decide)
  have hd : ContDiffAt ℝ 2 (gradient G) z :=
    (toDual ℝ E3).symm.contDiff.contDiffAt.comp z (hg.fderiv_right (m := 2) le_rfl)
  have hp : ContDiffAt ℝ 2 (fun _ : E3 => p) z := contDiffAt_const
  have h (i : ℕ) (hi : i ≠ 0) (hi' : (i : ℕ∞ω) ≤ 2) :
      ‖iteratedFDeriv ℝ i Z z‖ =
        max 0 (max ‖iteratedFDeriv ℝ i G z‖ ‖iteratedFDeriv ℝ i (D G) z‖) := by
    unfold Z
    rw [iteratedFDeriv_prodMk hp (hc.prodMk hd) hi',iteratedFDeriv_prodMk hc hd hi',
      iteratedFDeriv_const_of_ne hi,ContinuousMultilinearMap.opNorm_prod,
      ContinuousMultilinearMap.opNorm_prod,Pi.zero_apply,norm_zero]
    exact congrArg (fun t => max 0 (max ‖iteratedFDeriv ℝ i G z‖ t))
      ((toDual ℝ E3).symm.norm_iteratedFDeriv_comp_left (D G) z i)
  refine ⟨hp.prodMk (hc.prodMk hd),?_,?_⟩
  · have H := h 1 one_ne_zero (by norm_num)
    simp only [norm_iteratedFDeriv_one] at H
    exact H.trans_le (max_le hJ₀.le (max_le h₁ h₂))
  have H := h 2 (by decide) le_rfl
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,
    ← norm_iteratedFDeriv_fderiv (n := 1) (f := G),norm_iteratedFDeriv_one] at H
  exact H.trans_le (max_le hJ₀.le (max_le h₂ h₃))

private theorem tube_flux_chain {Z : E3 → Data} {Q : Data → E3} {z : E3} {L : ℝ}
    (hJ₀ : 0 < J₀) (hL : 0 < L)
    (hz : ContDiffAt ℝ 2 Z z) (hz₁ : ‖D Z z‖ ≤ J₀) (hz₂ : ‖D (D Z) z‖ ≤ J₀)
    (hq : ContDiffAt ℝ 2 Q (Z z)) (hq₁ : ‖D Q (Z z)‖ ≤ L) (hq₂ : ‖D (D Q) (Z z)‖ ≤ L) :
    ‖D (D (Q ∘ Z)) z‖ ≤ L * (J₀ ^ 2 + J₀) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_fderiv_comp_apply hq hz]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (D (D Q) (Z z) (D Z z u)).le_of_opNorm_le
    ((D (D Q) (Z z)).le_of_opNorm_le hq₂ (D Z z u)) (D Z z v)
  have h₂ := (D Q (Z z)).le_of_opNorm_le hq₁ (D (D Z) z u v)
  have hu := (D Z z).le_of_opNorm_le hz₁ u
  have hv := (D Z z).le_of_opNorm_le hz₁ v
  have huv := (D (D Z) z u).le_of_opNorm_le ((D (D Z) z).le_of_opNorm_le hz₂ u) v
  refine (add_le_add h₁ h₂).trans ?_
  calc
    _ ≤ L * (J₀ * ‖u‖) * (J₀ * ‖v‖) + L * (J₀ * ‖u‖ * ‖v‖) := by gcongr
    _ = _ := by ring

/-- The quotient depends only on the height scale, the surface normal
and the value and gradient of the integrand at each normal. -/
private noncomputable def tubeFluxQuotient (p : Data) : E3 :=
  (p.1.1.1 / p.2.1) • (p.1.2.1 • p.2.2 - ⟪p.2.2,p.1.1.2⟫ • p.1.2.2)

private theorem tube_flux_quotient (hl : 0 < l) (J₀ : ℝ) :
    let T := Icc (l / 2) J₀ ×ˢ closedBall (0 : E3) J₀
    let S := ((Icc (0 : ℝ) 2 ×ˢ sphere (0 : E3) 1) ×ˢ T) ×ˢ T
    ∃ L : ℝ, 0 < L ∧ ∀ p ∈ S, ContDiffAt ℝ 2 tubeFluxQuotient p ∧
      ‖D tubeFluxQuotient p‖ ≤ L ∧ ‖D (D tubeFluxQuotient) p‖ ≤ L := by
  intro T S
  have ht : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : IsCompact S := ((isCompact_Icc.prod (isCompact_sphere _ _)).prod ht).prod ht
  have hc (p) (hp : p ∈ S) : ContDiffAt ℝ 2 tubeFluxQuotient p := by
    have hu : p.2.1 ≠ 0 := ((half_pos hl).trans_le hp.2.1.1).ne'
    exact (contDiffAt_fst.fst.fst.div contDiffAt_snd.fst hu).smul
      ((contDiffAt_fst.snd.fst.smul contDiffAt_snd.snd).sub
        ((contDiffAt_snd.snd.inner ℝ contDiffAt_fst.fst.snd).smul contDiffAt_fst.snd.snd))
  have hd : ContinuousOn (D tubeFluxQuotient) S :=
    fun p hp => ((hc p hp).continuousAt_fderiv (by decide)).continuousWithinAt
  have he : ContinuousOn (D (D tubeFluxQuotient)) S :=
    fun p hp => (((hc p hp).fderiv_right (m := 1) le_rfl).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  obtain ⟨a,ha⟩ := hs.exists_bound_of_continuousOn hd
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuousOn (f := D (D tubeFluxQuotient)) he
  refine ⟨max 1 (max a b),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro p hp
  exact ⟨hc p hp,(ha p hp).trans (le_max_of_le_right (le_max_left _ _)),
    (hb p hp).trans (le_max_of_le_right (le_max_right _ _))⟩

/-- The bound on the Hessian is common to all integrands with the same
lower bound for F on unit normals and joint derivative bounds. -/
theorem tube_flux_bound_uniform (hl : 0 < l) (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n) →
      (∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) →
      (∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) →
      tubeChordBounds F J₀ → ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) 2, ∀ n : E3, ‖n‖ = 1 →
      ∀ N : E3, ‖N‖ ∈ Icc (1 / 2 : ℝ) 1 →
        let W := fun z => tubeFlux (F x) r z n
        ContDiffAt ℝ 2 W N ∧ ‖D (D W) N‖ ≤ C := by
  obtain ⟨L,hL,hQ⟩ := tube_flux_quotient hl J₀
  refine ⟨L * (J₀ ^ 2 + J₀),by positivity,?_⟩
  intro F hb hh hf hjet x hx r hr n hn N hN W
  have hx' : x ∈ B := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hx
  have h (z : E3) (hz : ‖z‖ ∈ Icc (1 / 2 : ℝ) 1) :=
    tube_flux_fiber hl hJ₀ (hb x hx') (hh x hx')
      (hf x hx' z (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hz.1))) hjet hx hz
  have ha := h n (by rw [hn]; exact ⟨by norm_num,le_rfl⟩)
  have hc := h N hN
  let p := ((r,n),F x n,gradient (F x) n)
  let Z : E3 → Data := fun z => (p,F x z,gradient (F x) z)
  have hD := hc.2.2.2
  have hz := tube_flux_data hJ₀ hc.2.2.1 hD.1 hD.2.1 hD.2.2 p
  have hq := hQ (Z N)
    ⟨⟨⟨hr,mem_sphere_zero_iff_norm.mpr hn⟩,ha.1,mem_closedBall_zero_iff.mpr ha.2.1⟩,
      hc.1,mem_closedBall_zero_iff.mpr hc.2.1⟩
  have hw : W = tubeFluxQuotient ∘ Z := rfl
  rw [hw]
  exact ⟨hq.1.comp N hz.1,tube_flux_chain (Z := Z) (Q := tubeFluxQuotient) hJ₀ hL hz.1
    hz.2.1 hz.2.2 hq.1 hq.2.1 hq.2.2⟩

theorem tube_flux_bound {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ x ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n)
    (hh : ∀ x ∈ B, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) 2, ∀ n : E3, ‖n‖ = 1 →
      ∀ N : E3, ‖N‖ ∈ Icc (1 / 2 : ℝ) 1 →
        let W := fun z => tubeFlux (F x) r z n
        ContDiffAt ℝ 2 W N ∧ ‖D (D W) N‖ ≤ C := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_flux_bound_uniform hl hJ₀
  exact ⟨C,hC,h hb hh hf hjet⟩

end RemovableSingularityLean.OneSidedCurvature
