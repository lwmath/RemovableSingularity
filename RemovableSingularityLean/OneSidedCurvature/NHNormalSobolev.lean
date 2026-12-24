/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHSecondDisk
import RemovableSingularityLean.LocalGeometry.DTNormLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Sobolev and Hölder bounds for the absolute normal height

§2. The signed height has constant sign on the
disk. Its weak Hessian and that of the absolute height are represented
by the same four functions up to this single sign.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem nh_sign_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} {f h : E → F} {a γ L : ℝ} (hsub : V ⊆ U) (ha : |a| = 1)
    (he : ∀ x ∈ U, h x = a • f x) (hb : nhBound U γ L f) : nhBound V γ L h := by
  constructor
  · intro x hx
    rw [he x (hsub hx),norm_smul,Real.norm_eq_abs,ha,one_mul]
    exact hb.1 x (hsub hx)
  intro x hx y hy
  rw [he x (hsub hx),he y (hsub hy),← smul_sub,norm_smul,Real.norm_eq_abs,ha,one_mul]
  exact hb.2 x (hsub hx) y (hsub hy)

private theorem nh_sign_weak {r a : ℝ} {q : ℝ≥0∞} {f g h : E → ℝ} {w : E}
    (hc : ContinuousOn h (closedBall 0 r)) (he : ∀ x ∈ ball 0 r, h x = a * f x)
    (hf : nhWeakDisk r q w f g) : nhWeakDisk r q w h (a • g) := by
  refine ⟨hc,hf.2.1.const_smul a,?_⟩
  intro φ hφ hs ht
  calc
    _ = a * ∫ x in ball 0 r, φ x * g x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_ball fun x _ => mul_left_comm _ a _
    _ = _ := by
      rw [hf.2.2 _ hφ hs ht,mul_neg,← integral_const_mul]
      apply congrArg Neg.neg
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [he x hx,mul_left_comm]

private theorem nh_lower_order_lp {r K C b : ℝ} {q : ℝ≥0∞} {f : E → ℝ}
    (hb : 0 < b) (hC : lpNorm (fun _ : E => K) q (volume.restrict (ball 0 r)) ≤ C)
    (hc : ContinuousOn f (ball 0 r)) (hf : ∀ x ∈ ball 0 r, ‖f x‖ ≤ K*b) :
    let μ := volume.restrict (ball (0 : E) r)
    MemLp f q μ ∧ lpNorm f q μ ≤ C*b := by
  obtain ⟨hm,hl⟩ := dt_lp_bounded (K := K*b) q hc (by
    intro x hx
    rw [← Real.norm_eq_abs]
    exact hf x hx)
  refine ⟨hm,hl.trans ?_⟩
  rw [show (fun _ : E => K*b) = b • (fun _ : E => K) from
    funext fun _ => mul_comm K b,lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg hb.le,mul_comm C]
  exact mul_le_mul_of_nonneg_left hC hb.le

/-- Componentwise version of the bounds in `gapnormal`. In the Hessian
entry Z k j, k labels the gradient component and j the weak derivative.
All radii, thresholds and constants precede the integrand and the graphs. -/
theorem nh_normal_sobolev {l L r R p γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ C*δ ≤ 1/2 ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (T : ℝ) (i : E →ₗᵢ[ℝ] E3) (u v : E → ℝ),
      0 < T → T ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n T i (1/4) u → dt_solution F q n T i (1/4) v →
      ((∀ y ∈ ball 0 1, u y < v y) ∨ ∀ y ∈ ball 0 1, v y < u y) →
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : E) 1 →
      u 0 + s * graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ δ → 0 < |s| ∧ ∃ t : E → ℝ, t 0 = s ∧ nhCross u v t r R ∧
      let h := fun x => |t x|
      let V := ball (0 : E) r
      let μ := volume.restrict V
      let P := ENNReal.ofReal p
      (∀ x ∈ V, ContDiffAt ℝ 1 h x ∧ |s| ≤ C*h x) ∧
      nhBound V γ (C*|s|) h ∧ nhBound V γ (C*|s|) (D h) ∧
      MemLp h P μ ∧ lpNorm h P μ ≤ C*|s| ∧
      (∀ k : Fin 2,
        let Y := fun x => D h x (e k)
        nhWeakDisk r P (e k) h Y ∧ lpNorm Y P μ ≤ C*|s|) ∧
      ∃ a : ℝ, |a| = 1 ∧ (∀ x ∈ V, h x = a * t x ∧ D h x = a • D t x) ∧
      ∃ Z : Fin 2 → Fin 2 → E → ℝ, ∀ k j,
        nhWeakDisk r P (e j) (fun x => D t x (e k)) (Z k j) ∧
        nhWeakDisk r P (e j) (fun x => D h x (e k)) (a • Z k j) ∧
        lpNorm (Z k j) P μ ≤ C*|s| ∧ lpNorm (a • Z k j) P μ ≤ C*|s| := by
  obtain ⟨ρ,hrρ,hρR⟩ := exists_between hrR
  obtain ⟨K,J,d,hK,_,hd,hd',_,hsecond⟩ := nh_second_disk hl hL hr hrρ hρR hR hp hγ hγ'
  let A := lpNorm (fun _ : E => K) (ENNReal.ofReal p) (volume.restrict (ball 0 r))
  let C := max K (max J A)
  have hKC : K ≤ C := le_max_left ..
  have hJC : J ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hAC : A ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hC := hK.trans_le hKC
  let δ := min d (1/2/C)
  have hδ : δ ≤ d := min_le_left ..
  have hδ' : C*δ ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ hC).mp (min_le_right ..)
  refine ⟨C,δ,hC,lt_min hd (by positivity),hδ.trans hd',hδ',?_⟩
  intro F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho s hz he hs
  obtain ⟨hb,t,ht₀,hc,hw⟩ := hsecond F hh hf hU hell q n T i u v ht ht' hn hi
    hu hv ho s hz he (hs.trans hδ)
  obtain ⟨hcross,_,htb,hdtb,hcomp,_⟩ := hc
  have hsub : ball (0 : E) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  refine ⟨hb,t,ht₀,fun x hx => hcross x (hsub hx),?_⟩
  intro h V μ P
  have hρ : ball (0 : E) ρ ⊆ ball 0 1 := ball_subset_ball (hρR.trans hR).le
  obtain ⟨a,ha,hsign⟩ : ∃ a : ℝ, |a| = 1 ∧ ∀ x ∈ ball 0 ρ, h x = a • t x := by
    rcases ho with hlt | hlt
    · refine ⟨1,abs_one,fun x hx => ?_⟩
      rw [one_smul]
      exact abs_of_pos ((hcross x hx).2.2.2.2.2.1.mpr (hlt x (hρ hx)))
    · refine ⟨-1,(abs_neg _).trans abs_one,fun x hx => ?_⟩
      rw [neg_one_smul]
      exact abs_of_neg ((hcross x hx).2.2.2.2.2.2.mpr (hlt x (hρ hx)))
  have hev (x) (hx : x ∈ ball (0 : E) ρ) : h =ᶠ[𝓝 x] a • t :=
    (isOpen_ball.eventually_mem hx).mono fun y hy => hsign y hy
  have hreg (x) (hx : x ∈ ball (0 : E) ρ) : ContDiffAt ℝ 1 h x :=
    (contDiffAt_const.smul (hcross x hx).1).congr_of_eventuallyEq (hev x hx)
  have hD (x) (hx : x ∈ ball (0 : E) ρ) : D h x = a • D t x := by
    rw [(hev x hx).fderiv_eq,fderiv_const_smul_field,Pi.smul_apply]
  have h₀ := nh_sign_bound hsub ha hsign htb
  have h₁ := nh_sign_bound hsub ha hD hdtb
  have hk := mul_le_mul_of_nonneg_right hKC hb.le
  obtain ⟨hm,hlp⟩ := nh_lower_order_lp hb hAC
    (fun x hx => (hreg x (hsub hx)).continuousAt.continuousWithinAt) h₀.1
  refine ⟨fun x hx => ⟨hreg x (hsub hx),(hcomp x (hsub hx)).trans
    (mul_le_mul_of_nonneg_right hKC (abs_nonneg _))⟩,
    nh_mono h₀ hk,nh_mono h₁ hk,hm,hlp,?_,a,ha,
    fun x hx => ⟨hsign x (hsub hx),hD x (hsub hx)⟩,?_⟩
  · intro k Y
    have hc' := nh_weak_disk_classical (e k) P
      (fun x hx => hreg x (closedBall_subset_ball hrρ hx))
    refine ⟨hc', (nh_lower_order_lp (f := Y) hb hAC ?_ ?_).2⟩
    · intro x hx
      have hy := (hreg x (hsub hx)).fderiv_right (m := 0) (by decide)
      exact (hy.continuousAt.clm_apply continuousAt_const).continuousWithinAt
    · intro x hx
      simpa only [(e).orthonormal.1 k,mul_one] using (D h x).le_of_opNorm_le (h₁.1 x hx) (e k)
  choose Z hZ hZ' using hw
  refine ⟨Z,fun k j => ?_⟩
  have hbound := (hZ' k j).trans (mul_le_mul_of_nonneg_right hJC hb.le)
  refine ⟨hZ k j,nh_sign_weak ?_ ?_ (hZ k j),hbound,?_⟩
  · intro x hx
    have hy := (hreg x (closedBall_subset_ball hrρ hx)).fderiv_right (m := 0) (by decide)
    exact (hy.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  · intro x hx
    rw [hD x (hsub hx),smul_apply,smul_eq_mul]
  · rwa [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,ha,one_mul]

end RemovableSingularityLean.OneSidedCurvature
