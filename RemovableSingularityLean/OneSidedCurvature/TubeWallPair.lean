/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallDensity
import RemovableSingularityLean.OneSidedCurvature.TubeWallJet
import RemovableSingularityLean.OneSidedCurvature.TubeWallMonotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ellipticity and growth of the difference flux

§4. Split the flux difference at the upper position
with the lower slope. Only the slope difference contributes to
the leading elliptic term. The remaining error is controlled by
the height difference without any Hessian bound on either graph.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric InnerProductSpace LocalGeometry RemovalCriteria
open scoped ContDiff RealInnerProductSpace
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Jet" => Plane × ℝ × Plane
local notation "Ω" => ball (0 : E3) 1
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem tube_wall_pair {F : E3 → E3 → ℝ} {l L : ℝ} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    (hl : 0 < l) (hL : 0 < L)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hu : ∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x,n)‖ ≤ L)
    (hell : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
      l * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n u u)
    (hn : ‖n‖ = 1) (hi : ∀ v, ⟪n,i v⟫ = 0)
    {y : Plane} {s t : ℝ} {p q : Plane} (hs : i y + s • n ∈ Ω)
    (ht : i y + t • n ∈ Ω) (hp : ‖p‖ ≤ 2) (hq : ‖q‖ ≤ 2) :
    let G := fun j : Jet => F (i j.1 + j.2.1 • n) (n - i j.2.2)
    let A := fderiv ℝ G (y,s,p) - fderiv ℝ G (y,t,q)
    ContDiffAt ℝ 2 G (y,s,p) ∧ ContDiffAt ℝ 2 G (y,t,q) ∧
      |A (0,1,0)| ≤ 3 * L * (|s - t| + ‖p - q‖) ∧
      (∀ v, |A (0,0,v)| ≤ 3 * L * (|s - t| + ‖p - q‖) * ‖v‖) ∧
      l / 3 ^ 3 * ‖p - q‖ ^ 2 ≤ A (0,0,p - q) + 3 * L * |s - t| * ‖p - q‖ := by
  intro G A
  let Z := fun (a : ℝ) (v : Plane) => (i y + a • n,n - i v)
  let J := fun a v => fderiv ℝ (Function.uncurry F) (Z a v)
  let W := Ω ×ˢ (closedBall (0 : E3) 3 ∩ {v : E3 | ⟪n,v⟫ = 1})
  have hv (v) : ⟪n,n - i v⟫ = 1 := by
    rw [inner_sub_right,hi,real_inner_self_eq_norm_sq,hn,one_pow,sub_zero]
  have hne (v) : n - i v ≠ 0 := by
    intro he
    have hu' := hv v
    rw [he,inner_zero_right] at hu'
    exact zero_ne_one hu'
  have hw (a v) (ha : i y + a • n ∈ Ω) (hb : ‖v‖ ≤ 2) : Z a v ∈ W := by
    refine ⟨ha,mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans ?_),hv v⟩
    rw [hn,i.norm_map]
    linarith only [hb]
  have hdist (v) : dist (Z s v) (Z t q) ≤ |s - t| + ‖v - q‖ := by
    rw [Prod.dist_eq]
    simp only [Z,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,
      norm_smul,hn,mul_one,Real.norm_eq_abs,sub_sub_sub_cancel_left,← map_sub,i.norm_map]
    rw [norm_sub_rev q v]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hlip (v) (hv' : ‖v‖ ≤ 2) :
      ‖J s v - J t q‖ ≤ 3 * L * (|s - t| + ‖v - q‖) :=
    (tube_wall_jet hn hh hf hu _ (hw s v hs hv') _ (hw t q ht hq)).trans
      (mul_le_mul_of_nonneg_left (hdist v) (by positivity))
  have hs' := hf _ hs _ (hne p)
  have ht' := hf _ ht _ (hne q)
  have hm' := hf _ hs _ (hne q)
  obtain ⟨hgs,hs₁,hs₂⟩ := tube_wall_density hs'
  obtain ⟨hgt,ht₁,ht₂⟩ := tube_wall_density ht'
  have hdiff (v) : A (0,0,v) = (J s p - J t q) (0,-i v) := by
    unfold A G
    rw [sub_apply,hs₂,ht₂]
    rfl
  have hn' (v) : ‖((0 : E3),-i v)‖ = ‖v‖ := by simp [Prod.norm_def]
  refine ⟨hgs,hgt,?_,?_,?_⟩
  · have h := (J s p - J t q).le_of_opNorm_le (hlip p hp) (n,0)
    rw [Real.norm_eq_abs,Prod.norm_def,hn,norm_zero,max_eq_left zero_le_one,mul_one] at h
    unfold A G
    rw [sub_apply,hs₁,ht₁]
    exact h
  · intro v
    have h := (J s p - J t q).le_of_opNorm_le (hlip p hp) (0,-i v)
    rwa [Real.norm_eq_abs,hn',← hdiff] at h
  · have h := (J s q - J t q).le_of_opNorm_le (hlip q hq) (0,-i (p - q))
    rw [Real.norm_eq_abs,hn',sub_self,norm_zero,add_zero] at h
    have hreg (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (F (i y + s • n)) z :=
      ((hf _ hs z hz).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp
        (f := fun w => (i y + s • n,w)) z (contDiffAt_const.prodMk contDiffAt_id)
    have hmono := tube_wall_monotone hl (hh _ hs) hreg (hell _ hs) hn hi hp hq
    have he : (J s p - J s q) (0,-i (p - q)) =
        (fderiv ℝ (F (i y + s • n)) (n - i p) - fderiv ℝ (F (i y + s • n)) (n - i q))
          (-i (p - q)) := by
      unfold J Z
      rw [sub_apply,tube_wall_vertical hs',tube_wall_vertical hm']
      rfl
    rw [← he] at hmono
    rw [hdiff]
    simp only [sub_apply] at hmono h ⊢
    linarith only [hmono,(abs_le.mp h).1]


end RemovableSingularityLean.OneSidedCurvature
