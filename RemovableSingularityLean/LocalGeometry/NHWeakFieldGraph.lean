/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.DTJetSolution
public import RemovableSingularityLean.LocalGeometry.SLGraph
import Mathlib.Tactic.NormNum

/-!
# Weak third derivatives with component bounds

§2. Use the same witnesses that integrate by parts in graphbound.
Extract the individual Lᵖ bounds for each Hessian component and for
each of its weak derivatives.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem nh_weak_one {f : Fin 2 → ℝ} (hf : ∀ i, 0 ≤ f i) (j : Fin 2) :
    f j ≤ ∑ i, f i := Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ _)

theorem nh_weak_field_graph {l L r p : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : E →ₗᵢ[ℝ] E3) (u : E → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i (1/4) u →
      let V := ball (0 : E) r
      let μ := volume.restrict V
      let q := ENNReal.ofReal p
      let H := fun i j x => D (D u) x (e i) (e j)
      ∃ g : Fin 2 → Fin 2 → Fin 2 → E → ℝ,
        (∀ i j k, MemLp (H i j) q μ ∧ MemLp (g i j k) q μ ∧
          lpNorm (H i j) q μ ≤ C ∧ lpNorm (g i j k) q μ ≤ C) ∧
        ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
          ∀ i j k, (∫ x in V, g i j k x * φ x) = -(∫ x in V, H i j x * D φ x (e k)) := by
  obtain ⟨C,_,hgraph⟩ := graphbound_of_graph_equation hl hL (1/4) hr hr' hp
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro F hh hf hU hell a n t i u ht ht' hn hi hu V μ q H
  obtain ⟨g,_,hm,hw,_,hs⟩ :=
    hgraph F hh hf hU hell a n t i u ht ht' hn hi hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  have hh₁ := le_of_add_le_of_nonneg_left hs
    (Real.iSup_nonneg fun x => Real.iSup_nonneg fun y =>
      div_nonneg (norm_nonneg (D (D u) x - D (D u) y)) (Real.rpow_nonneg dist_nonneg _))
  have hh₂ := le_of_add_le_of_nonneg_left hh₁ (Real.iSup_nonneg fun x => norm_nonneg (D (D u) x))
  have hh₃ := le_of_add_le_of_nonneg_left hh₂ (Real.iSup_nonneg fun x => norm_nonneg (D u x))
  have hh₄ := le_of_add_le_of_nonneg_left hh₃ (Real.iSup_nonneg fun _ => abs_nonneg _)
  let A := fun i j => lpNorm (H i j) q μ
  let G := fun i j k => lpNorm (g i j k) q μ
  have hA (i j) : 0 ≤ A i j := lpNorm_nonneg
  have hG (i j k) : 0 ≤ G i j k := lpNorm_nonneg
  have hA' (i) := Finset.sum_nonneg (s := Finset.univ) fun j _ => hA i j
  have hG' (i j) := Finset.sum_nonneg (s := Finset.univ) fun k _ => hG i j k
  have hG'' (i) := Finset.sum_nonneg (s := Finset.univ) fun j _ => hG' i j
  have htotal : (∑ i, ∑ j, A i j) + (∑ i, ∑ j, ∑ k, G i j k) ≤ max C 1 := by
    rw [add_assoc] at hh₄
    exact (le_of_add_le_of_nonneg_right hh₄
      (add_nonneg lpNorm_nonneg (Finset.sum_nonneg fun _ _ => lpNorm_nonneg))).trans
      (le_max_left _ _)
  have hTA := le_of_add_le_of_nonneg_left htotal (Finset.sum_nonneg fun i _ => hG'' i)
  have hTG := le_of_add_le_of_nonneg_right htotal (Finset.sum_nonneg fun i _ => hA' i)
  refine ⟨g, ?_, fun φ hφ hc hs i j k => (hw φ hφ hc hs i j k).2.2⟩
  intro i j k
  exact ⟨(hm i j k).2.1,(hm i j k).2.2,
    (nh_weak_one (hA i) j).trans ((nh_weak_one hA' i).trans hTA),
    (nh_weak_one (hG i j) k).trans ((nh_weak_one (hG' i) j).trans
      ((nh_weak_one hG'' i).trans hTG))⟩

end RemovableSingularityLean.LocalGeometry
