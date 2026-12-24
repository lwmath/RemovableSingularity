/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHWeakFieldGraph
public import RemovableSingularityLean.LocalGeometry.NHWeakFieldSlope
import RemovableSingularityLean.LocalGeometry.NHFieldJet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Uniform weak second derivative estimates for the graph normal

§2. The two components use the same graphbound
witnesses and the same disk. The weak derivative identities use
compactly supported C¹ tests.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

/-- The horizontal and vertical normal components have simultaneous
Lᵖ representatives of the second derivatives with a uniform bound. -/
theorem nh_weak_field {l L r p : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hr' : r < 1) (hp : 1 < p) :
    ∃ H : ℝ, 0 < H ∧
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
      let N := fun x => graphNormalHorizontal (D u x)
      let a := fun x => graphNormalVertical (D u x)
      let μ := volume.restrict V
      let q := ENNReal.ofReal p
      ∃ T : Fin 2 → Fin 2 → E → E, ∃ B : Fin 2 → Fin 2 → E → ℝ,
        ∀ i j, MemLp (T i j) q μ ∧ MemLp (B i j) q μ ∧
          lpNorm (T i j) q μ ≤ H ∧ lpNorm (B i j) q μ ≤ H ∧
          ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
            (∫ x in V, φ x • T i j x) = -(∫ x in V, D φ x (e j) • D N x (e i)) ∧
            (∫ x in V, φ x * B i j x) = -(∫ x in V, D φ x (e j) * D a x (e i)) := by
  obtain ⟨C,hC,hgraph⟩ := nh_weak_field_graph hl hL hr hr' hp
  obtain ⟨J,hJ,hjet⟩ := nh_field_jet hl hL hr hr'
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  let F₁ := fun v : E => graphNormalHorizontal (toDual ℝ E v)
  let F₂ := fun v : E => graphNormalVertical (toDual ℝ E v)
  have hc₁ : ContDiff ℝ 3 F₁ :=
    (contDiff_graphNormalHorizontal.comp (toDual ℝ E).contDiff).of_le (by simp)
  have hc₂ : ContDiff ℝ 3 F₂ :=
    (contDiff_graphNormalVertical.comp (toDual ℝ E).contDiff).of_le (by simp)
  have hq := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨P,hP,h₁⟩ := nh_weak_field_slope hc₁ hr' hJ hC hq
  obtain ⟨Q,_,h₂⟩ := nh_weak_field_slope hc₂ hr' hJ hC hq
  refine ⟨max P Q,hP.trans_le (le_max_left _ _),?_⟩
  intro F hh hf hU hell z n t i u ht ht' hn hi hu V N a μ q
  obtain ⟨g,hg,hw⟩ := hgraph F hh hf hU hell z n t i u ht ht' hn hi hu
  have hj := hjet F hh hf hU hell z n t i u ht ht' hn hi hu
  obtain ⟨T,hT⟩ := h₁ u g hu.1 hj hg hw
  obtain ⟨B,hB⟩ := h₂ u g hu.1 hj hg hw
  have he₁ : (fun x => F₁ (gradient u x)) = N := by
    funext x
    simp only [F₁,N,toDual_gradient]
  have he₂ : (fun x => F₂ (gradient u x)) = a := by
    funext x
    simp only [F₂,a,toDual_gradient]
  refine ⟨T,B,?_⟩
  intro i j
  obtain ⟨htm,htb,htw⟩ := hT i j
  obtain ⟨hbm,hbb,hbw⟩ := hB i j
  refine ⟨htm,hbm,htb.trans (le_max_left _ _),hbb.trans (le_max_right _ _),?_⟩
  intro φ hφ hc hs
  rw [← he₁, ← he₂]
  exact ⟨htw φ hφ hc hs,hbw φ hφ hc hs⟩

end RemovableSingularityLean.LocalGeometry
