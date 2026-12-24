/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.DirectionSolution
public import RemovableSingularityLean.RemovalCriteria.ComparisonFromCircle
import RemovableSingularityLean.RemovalCriteria.ComparisonTraceHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The local classical family for counting directions

§3. Use one implicit solution in the neighborhood
of a direction for every label. Keep the planar PDE and the gradient
representative of that solution together with its ambient lift.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set RemovalCriteria NormedSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "Q" => (E3 × ℝ × ℝ)
local notation "B" => ball (0 : E3) 1
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "J" => Ioo (-1 : ℝ) 1

@[expose] def directionSheet (F : E3 → E3 → ℝ) (n : E3) (i : Plane →ₗᵢ[ℝ] E3)
    (h δ : ℝ) (u : ℝ → C(K,ℝ)) (g : ℝ → C(K,Plane)) : Prop :=
  let v := fun t => diskValue (u t)
  let L := i.toContinuousLinearMap
  comparisonDisks (fun x => F (h • x)) n (fun t x => v t (L.adjoint x)) δ ∧
  ∀ t ∈ J,
    (∀ y : K, ‖y.val‖ = 1 → u t y = t) ∧
    (∀ y : K, ‖y.val‖ < 1 → HasFDerivAt (v t) (innerSL ℝ (g t y)) y.val) ∧
    ∀ y ∈ ball (0 : Plane) 1, |v t y - t| ≤ 1 / 4 ∧ ContDiffAt ℝ 2 (v t) y ∧
      ‖fderiv ℝ (v t) y‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ (v t)) y‖ ≤ δ ∧
      (∑ j, ∑ k, comparisonA F h n L y (v t y) (gradient (v t) y) j k *
        fderiv ℝ (fderiv ℝ (v t)) y (e j) (e k)) =
        comparisonB F h n L y (v t y) (gradient (v t) y)

theorem direction_classical (hdir : diskDirichletL4) (hsch : diskSchauder)
    {F : E3 → E3 → ℝ} {l δ : ℝ} (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) (hδ : 0 < δ)
    {n : E3} (hn : ‖n‖ = 1) :
    ∃ (i : E3 → (Plane →L[ℝ] E3)) (u : Q → C(K,ℝ)) (g : Q → C(K,Plane)),
      ContDiffAt ℝ 1 i n ∧
      (∀ t : ℝ, ContDiffAt ℝ 1 u (n,0,t) ∧ ContDiffAt ℝ 1 g (n,0,t)) ∧
      (∀ᶠ d in 𝓝 n, ∀ t : ℝ, u (d,0,t) = ContinuousMap.const K t) ∧
      ∀ᶠ q : E3 × ℝ in 𝓝 (n,(0 : ℝ)), q.1 ≠ 0 ∧ |q.2| < 1 / 8 ∧
        ∃ j : Plane →ₗᵢ[ℝ] E3, i q.1 = j.toContinuousLinearMap ∧
          (∀ w, ⟪NormedSpace.normalize q.1,w⟫ = 0 ↔ ∃ z, j z = w) ∧
          directionSheet F (NormedSpace.normalize q.1) j q.2 δ
            (fun t => u (q.1,q.2,t)) (fun t => g (q.1,q.2,t)) := by
  obtain ⟨i,hi,hj⟩ := direction_local_frame hn
  obtain ⟨j,hij,hj'⟩ := hj.self_of_nhds
  rw [normalize_eq_self_of_norm_eq_one hn] at hj'
  have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hb : (0 : E3) ∈ B := mem_ball_self one_pos
  obtain ⟨u,g,hc,hz,hs⟩ := direction_solution hdir hn hi hij
    (fun y => (hj' _).mpr ⟨y,rfl⟩) (hF 0 hb n hn') hl (hell 0 hb n hn)
  obtain ⟨ε,he,he',ρ,hr,hr',hclass⟩ := comparison_classical hsch hl hh hF hell hδ
  refine ⟨i,u,g,hi,hc,hz.mono (fun _ hd t => (hd t).1), ?_⟩
  have hr₀ : ∀ᶠ h : ℝ in 𝓝 0, |h| < ρ :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hr : |(0 : ℝ)| < ρ))
  filter_upwards [hs ε he, continuous_fst.continuousAt.eventually hj,
    continuous_fst.continuousAt.eventually (eventually_ne_nhds hn'), continuous_snd.continuousAt.eventually hr₀]
    with q hq hq' hd hρ
  obtain ⟨j,hij',ho⟩ := hq'
  have hn₀ := norm_normalize hd
  refine ⟨hd,hρ.trans_le hr',j,hij',ho,?_⟩
  let U := fun t => u (q.1,q.2,t)
  have hv (t : ℝ) (ht : |t| ≤ 1) :
      ‖U t - ContinuousMap.const K t‖ < 1 / 4 ∧
      ∃ d, HasDerivAt (fun s => U s - ContinuousMap.const K s) d t ∧ ‖d‖ < 1 / 4 := by
    obtain ⟨h₁,_,⟨d,h₂,h₃⟩,_⟩ := hq t ht
    exact ⟨h₁.trans_le he', d,h₂,h₃.trans_le he'⟩
  have hheight := comparison_trace_height (u := fun s => U s - ContinuousMap.const K s) hv
  simp only [sub_add_cancel] at hheight
  suffices hh' : ∀ t ∈ J,
      (∀ y : K, ‖y.val‖ = 1 → U t y = t) ∧
      (∀ y : K, ‖y.val‖ < 1 → HasFDerivAt (diskValue (U t)) (innerSL ℝ (g (q.1,q.2,t) y)) y.val) ∧
      ∀ y ∈ ball (0 : Plane) 1, let v := diskValue (U t)
        |v y - t| ≤ 1 / 4 ∧ ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 1 ∧
          ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ δ ∧
          (∑ a, ∑ b, comparisonA F q.2 (NormedSpace.normalize q.1) j.toContinuousLinearMap y (v y)
            (gradient v y) a b * fderiv ℝ (fderiv ℝ v) y (e a) (e b)) =
            comparisonB F q.2 (NormedSpace.normalize q.1) j.toContinuousLinearMap y (v y) (gradient v y) by
    refine ⟨comparison_disks_of_planar (u := fun t => diskValue (U t)) hh hF
      (hρ.trans_le (hr'.trans (by norm_num))) hn₀ ho hheight.1 hheight.2.1 hheight.2.2 ?_, hh'⟩
    exact fun t ht y hy => ((hh' t ht).2.2 y hy).2
  intro t ht
  have ht' := abs_le.mpr (Ioo_subset_Icc_self ht)
  obtain ⟨hu,hg,_,hb',hm,W,hw⟩ := hq t ht'
  rw [hij'] at hw
  refine ⟨hb', hw.1.1, ?_⟩
  have ha : diskAngular (fun _ => 0) ε := by
    simp only [diskAngular, abs_zero, deriv_const', deriv_const, sub_self]
    exact ⟨fun _ => he.le, contDiff_const, fun _ => ⟨he.le, he.le⟩,
      fun t s => mul_nonneg he.le (Real.rpow_nonneg (abs_nonneg _) _)⟩
  have hb₁ (y : K) : |U t y - t| ≤ ε := by
    rw [← Real.norm_eq_abs]
    exact ((U t - ContinuousMap.const K t).norm_coe_le_norm y).trans hu.le
  have hrim (w : Circle) : U t (diskRim w) = 0 + t := by
    rw [zero_add]
    exact hb' _ (by simp [diskRim])
  have heq := hclass _ j q.2 t _ hn₀ (fun y => (ho _).mpr ⟨y,rfl⟩) hρ.le ht' continuous_const
    ha (U t) _ W hw hrim hb₁ (hg.le.trans (he'.trans (by norm_num)))
    (fun y z => (hm y z).trans (mul_le_mul_of_nonneg_right (he'.trans (by norm_num))
      (Real.sqrt_nonneg _)))
  exact fun y hy => ⟨hheight.2.1 t (Ioo_subset_Icc_self ht) y (ball_subset_closedBall hy),
    heq y hy⟩

end RemovableSingularityLean.FiniteGenus
