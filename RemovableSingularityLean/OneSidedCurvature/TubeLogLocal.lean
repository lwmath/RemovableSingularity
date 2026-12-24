/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates for the logarithmic test on a local equation

§4. Evaluate the reference vertical Hessian at the
surface point. This needs the two derivatives of the graph and three
of the integrand, independently of the shift.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_local_uniform {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {g : E3 → ℝ} {τ : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      let H := fun y => h y + τ
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → S ⊆ U → x ∈ S → defines_surface_at 2 g S x → 0 < H x →
      let A := fun y => tubeMetric F y (N y)
      let v := fun y => svProj (N y) (leafNormal g y)
      let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
      let b := fun t => tubeLogComponent F e t w (leafNormal g)
      let s := tubeLogSquare F e w (leafNormal g) τ
      0 < s x ∧ l * f ^ 2 + H x ^ 2 ≤ s x ∧ s x ≤ C * f ^ 2 + H x ^ 2 ∧
        DifferentiableAt ℝ v x ∧ ContDiffAt ℝ 1 A x ∧ DifferentiableAt ℝ H x ∧
        ‖gapBaseGradient S s x - (2 : ℝ) • G (A x (v x))‖ ≤ C * (f + H x) ^ 2 ∧
        ∀ t, ‖t‖ = 1 → |b t x| ≤ C * f ∧
          ‖gapBaseGradient S (b t) x - G (A x t)‖ ≤ C * f := by
  obtain ⟨K,hK,hmtr⟩ := tube_metric hJ₀
  obtain ⟨J,hJ,hjet⟩ := tube_log_metric hL hJ₀
  refine ⟨K + J + 2,by positivity,?_⟩
  intro F hh hf hell hchord
    S U e x w g τ h f N H ho hu he hw hd hm hs hsu hx hg hp A v G b s
  have hxU := hsu hx
  have hxB : x ∈ B := closedBall_subset_ball (by norm_num) (hu hxU)
  obtain ⟨hreg,hDA⟩ := hjet hf hchord (hu hxU) he (hw x hxU) (hd x hxU) (hm x hxU)
  obtain ⟨_,hr,_,_⟩ := tube_height_jet he hw hd hm hxU
  have hn : ‖N x‖ = 1 := NormedSpace.norm_normalize
    (norm_pos_iff.mp (zero_lt_one.trans_le hr.1))
  obtain ⟨_,hsym,hA,_,_⟩ := hmtr hh hf hchord (hu hxU) hn hn (by rw [real_inner_self_eq_norm_sq]; positivity)
  obtain ⟨heq,hv,_,_⟩ := tube_angular_gradient hs hx hg he ((ho.eventually_mem hxU).mono hw)
  have heq' : f = ‖v x‖ := heq.self_of_nhdsWithin hx
  have hfp : 0 ≤ f := heq'.symm ▸ norm_nonneg _
  obtain ⟨_,_,hhr,hhg⟩ := weight_tilt hs he
    (fun z hz => hw z (hsu hz)) (fun z hz => hd z (hsu hz)) τ
  have hH : DifferentiableAt ℝ H x := (hhr x hx).differentiableAt one_ne_zero
  have hb : ‖A x (v x)‖ ≤ K * f := by rw [heq']; exact (A x).le_of_opNorm_le hA _
  have hlo : l * f ^ 2 + H x ^ 2 ≤ s x := by
    change l * f ^ 2 + H x ^ 2 ≤ ⟪tubeMetric F x (N x) (v x),v x⟫ + H x ^ 2
    rw [tube_metric_inner,heq']
    exact add_le_add_left (hell x hxB (N x) hn _ (tube_proj_tangent hn _)) _
  have hhi : ⟪A x (v x),v x⟫ ≤ (K + J + 2) * f ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [← heq',sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right
      (by linarith : K ≤ K + J + 2) hfp)) hfp
  refine ⟨lt_of_lt_of_le (by positivity) hlo,hlo,add_le_add_left hhi _,hv,hreg,hH,?_,?_⟩
  · have hh' : ‖gapBaseGradient S H x‖ ≤ 2 * ‖v x‖ := by rw [← heq']; exact hhg x hx
    refine (tube_log_sjet hs hx hg hv (hreg.differentiableAt one_ne_zero)
      hsym hDA hH hp.le hh').trans ?_
    rw [← heq']
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  intro t ht
  constructor
  · refine (abs_real_inner_le_norm t (A x (v x))).trans ?_
    rw [ht,one_mul]
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) hfp)
  refine (tube_log_bjet hs hx hg hv (hreg.differentiableAt one_ne_zero) hsym hDA t ht).trans ?_
  rw [← heq']
  exact mul_le_mul_of_nonneg_right (by linarith) hfp

/-- Specialization to one integrand by compactness. -/
theorem tube_log_local {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {g : E3 → ℝ} {τ : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      let H := fun y => h y + τ
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → S ⊆ U → x ∈ S → defines_surface_at 2 g S x → 0 < H x →
      let A := fun y => tubeMetric F y (N y)
      let v := fun y => svProj (N y) (leafNormal g y)
      let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
      let b := fun t => tubeLogComponent F e t w (leafNormal g)
      let s := tubeLogSquare F e w (leafNormal g) τ
      0 < s x ∧ l * f ^ 2 + H x ^ 2 ≤ s x ∧ s x ≤ C * f ^ 2 + H x ^ 2 ∧
        DifferentiableAt ℝ v x ∧ ContDiffAt ℝ 1 A x ∧ DifferentiableAt ℝ H x ∧
        ‖gapBaseGradient S s x - (2 : ℝ) • G (A x (v x))‖ ≤ C * (f + H x) ^ 2 ∧
        ∀ t, ‖t‖ = 1 → |b t x| ≤ C * f ∧
          ‖gapBaseGradient S (b t) x - G (A x t)‖ ≤ C * f := by
  obtain ⟨J₀,hJ₀,hchord⟩ := tube_chord_bounds_exists hf
  obtain ⟨K,hK,h⟩ := tube_log_local_uniform hl hL hJ₀
  exact ⟨K,hK,h hh hf hell hchord⟩

end RemovableSingularityLean.OneSidedCurvature
