/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutProfile
public import RemovableSingularityLean.OneSidedCurvature.TubeCutSupport
public import RemovableSingularityLean.OneSidedCurvature.TubeCutDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A compact intrinsic cutoff on the surface

§4. The argument works across components. Cap the
distance at the outer radius and compose with the harmonic profile.
Only the transition at the current distance contributes to the
pointwise gradient estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

private theorem tube_cut_compose {S : Set E3} {d : E3 → ℝ} {g : ℝ → ℝ}
    {x y : E3} {C : ℝ} (hc : 0 ≤ C) (h : |g (d y) - g (d x)| ≤ C * |d y - d x|)
    (hd : edist (d y) (d x) ≤ intrinsicEDist S y x) :
    edist (g (d y)) (g (d x)) ≤ E C * intrinsicEDist S y x := by
  refine le_trans ?_ (mul_le_mul_right hd _)
  rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

theorem tube_cut_surface {S Z K : Set E3} {n : ℕ} {t : ℝ}
    (hs : embedded_surface S) (hn : 0 < n) (ht : 0 < t)
    (hk : IsCompact K) (hks : K ⊆ S) :
    let V := fun j => {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (tubeCutScale j * t)}
    let a := fun j : ℕ => (4 * (1 / ((j : ℝ) + 1) / tubeCutSum n / (tubeCutScale j * t))) ^ 2
    V n ⊆ K → ∃ ζ : E3 → ℝ, (∃ b, LipschitzOnWith b ζ S) ∧
      HasCompactSupport (S.domRestrict ζ) ∧
      (∀ y ∈ S, (∃ z ∈ Z, intrinsicEDist S z y < E (2 * t)) → ζ y = 1) ∧
      (∀ y ∈ S, ζ y ^ 2 ≤ (V n).indicator (fun _ => (1 : ℝ)) y) ∧
      (∀ y ∈ S, ‖gapBaseGradient S ζ y‖ ^ 2 ≤
        ∑ j ∈ Finset.range n, (V (j+1)).indicator (fun _ => a j) y) := by
  intro V a hv
  let r := fun j => tubeCutScale j * t
  let w := fun j : ℕ => 1 / ((j : ℝ) + 1) / tubeCutSum n
  let g := fun s => ∑ j ∈ Finset.range n, tubeCutRamp (r j) (w j) s
  let d := tubeCutDistance S Z (r n)
  let ζ := fun x => g (d x)
  have hr : 2 * t ≤ r n := mul_le_mul_of_nonneg_right (tube_cut_scale n).1 ht.le
  obtain ⟨_,hd,hiff⟩ := tube_cut_distance (S := S) (Z := Z)
    ((mul_pos zero_lt_two ht).le.trans hr)
  obtain ⟨hg,hg₁,hg₀,⟨B,hB,hgB⟩,hgl⟩ := tube_cut_profile hn ht
  have hoff (x) (hx : x ∈ S) (h' : x ∉ V n) : ζ x = 0 :=
    hg₀ (d x) (le_of_not_gt fun h => h' ⟨hx,(hiff le_rfl x).mp h⟩)
  have hb (x) (_ : x ∈ S) (y) (_ : y ∈ S) : edist (ζ x) (ζ y) ≤ E B * intrinsicEDist S x y :=
    tube_cut_compose (g := g) (d := d) hB (hgB (d x) (d y)) (hd x y)
  obtain ⟨hl,hc⟩ := tube_cut_support hs hk hks (fun x hx h => hoff x hx fun h' => h (hv h')) hb
  refine ⟨ζ,hl,hc,fun y _ h => hg₁ (d y) ((hiff hr y).mpr h).le,?_,?_⟩
  · intro y hy
    by_cases h : y ∈ V n
    · rw [indicator_of_mem h]
      have h' : ζ y ∈ Icc (0 : ℝ) 1 := hg (d y)
      exact (pow_le_pow_left₀ h'.1 h'.2 2).trans_eq (one_pow _)
    rw [indicator_of_notMem h,hoff y hy h]
    exact (by norm_num)
  intro x hx
  obtain ⟨C,hC,hnear,hcase⟩ := hgl (d x)
  have hgrad : ‖gapBaseGradient S ζ x‖ ≤ 4 * C := by
    refine tube_cut_gradient hs hx hC ?_
    have hcont : ContinuousOn d S := tube_cut_distance_continuous hs
    filter_upwards [(hcont x hx).eventually hnear] with y hy
    rw [intrinsicEDist_comm]
    exact tube_cut_compose (g := g) (d := d) hC hy (hd y x)
  have hnn (j) (_ : j ∈ Finset.range n) : 0 ≤ (V (j+1)).indicator (fun _ => a j) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  refine (pow_le_pow_left₀ (norm_nonneg _) hgrad 2).trans ?_
  rcases hcase with hzero | ⟨j,hj,hj',heq⟩
  · rw [hzero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg hnn
  have hjn : r (j+1) ≤ r n :=
    mul_le_mul_of_nonneg_right (tube_cut_scale_mono (Finset.mem_range.mp hj)) ht.le
  have hmem : x ∈ V (j+1) := ⟨hx,(hiff hjn x).mp hj'⟩
  refine le_trans ?_ (Finset.single_le_sum hnn hj)
  rw [indicator_of_mem hmem,heq]


end RemovableSingularityLean.OneSidedCurvature
