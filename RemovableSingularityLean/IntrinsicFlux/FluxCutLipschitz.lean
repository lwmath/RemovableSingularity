/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCutSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A Lipschitz test on the return graph

§5. Only the original compact support needs a uniform
Lipschitz bound for the cutoff. When one point is outside this
support, the Lipschitz bound of the original test suffices.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => intrinsicEDist


variable {S V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

variable {Y : Set E3} {b : ℝ}

theorem flux_cut_range (S Y : Set E3) (s : E3 → ℝ) (b : ℝ) (x : E3) :
    fluxTurnCut S Y s b x ∈ Icc (0:ℝ) 1 := by
  unfold fluxTurnCut
  split
  · exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem flux_cut_lipschitz (hs : embedded_surface S)
    (hsel : FluxTurnSelection S V K H d k P A T)
    (hb : b ∈ Ioc (0:ℝ) (1/8))
    {f : E3 → ℝ} (hc : HasCompactSupport (S.domRestrict f))
    (hf : closure {x ∈ S | f x ≠ 0} ⊆ S ∩ V)
    (hl : ∃ L, LipschitzOnWith L f S) :
    let s := fluxRadius S P d k
    let χ := fluxTurnCut S Y s b
    ∃ J, LipschitzOnWith J (fun z => f z * χ z) S := by
  intro s χ
  let C := closure {x ∈ S | f x ≠ 0}
  have hk : IsCompact C := flux_support_compact hc
  have hχ : LocallyLipschitzOn C χ := by
    intro p hp
    obtain ⟨W,hw,hlip⟩ := (flux_cut_near (Y := Y) hs (hf hp).1 hb
      (flux_cut_window hsel (hf hp) hb).1).2.1
    exact ⟨_,W,nhdsWithin_mono p (hf.trans inter_subset_left) hw,hlip⟩
  obtain ⟨J,hJ⟩ := hχ.exists_lipschitzOnWith_of_compact hk
  obtain ⟨L,hL⟩ := hl
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
    (hL.continuousOn.mono (hf.trans inter_subset_left))
  let B := L + M.toNNReal*J
  have hχ₁ (x) : |χ x| ≤ 1 := (abs_of_nonneg (flux_cut_range S Y s b x).1).trans_le
    (flux_cut_range S Y s b x).2
  have hout (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hz : f y = 0) :
      dist (f x * χ x) (f y * χ y) ≤ (B:ℝ)*dist x y := by
    have h := (hL.weaken (show L ≤ B from le_self_add)).dist_le_mul x hx y hy
    rw [hz,Real.dist_eq,sub_zero] at h
    rw [hz,zero_mul,Real.dist_eq,sub_zero,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₁ x)).trans h
  refine ⟨B,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hy₀ : f y = 0
  · exact hout x hx y hy hy₀
  by_cases hx₀ : f x = 0
  · rw [dist_comm,dist_comm x y]
    exact hout y hy x hx hx₀
  have hxc : x ∈ C := subset_closure ⟨hx,hx₀⟩
  have hyc : y ∈ C := subset_closure ⟨hy,hy₀⟩
  have hm : |f y| ≤ (M.toNNReal:ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (hM y hyc).trans (Real.le_coe_toNNReal _)
  have h₁ := hL.dist_le_mul x hx y hy
  have h₂ := hJ.dist_le_mul x hxc y hyc
  rw [Real.dist_eq] at h₁ h₂
  rw [Real.dist_eq,show f x * χ x - f y * χ y =
    (f x-f y)*χ x + f y*(χ x-χ y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hχ₁ x)).trans h₁)
    (mul_le_mul hm h₂ (abs_nonneg _) (by positivity))).trans_eq ?_
  simp only [B,NNReal.coe_add,NNReal.coe_mul]
  ring

end RemovableSingularityLean.IntrinsicFlux
