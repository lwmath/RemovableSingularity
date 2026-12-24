/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.ComparisonDisks
public import RemovableSingularityLean.RemovalCriteria.ComparisonClassical
import RemovableSingularityLean.RemovalCriteria.ComparisonUniform
import RemovableSingularityLean.RemovalCriteria.ComparisonTraceHeight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison disks matching the given angular trace

§3. The Hessian tolerance is fixed by the sliding
argument. Choose the size of the trace and scale before the normal or
circle parametrization. The same extension is used at every height.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter MeasureTheory Metric Topology Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : Plane) 1
local notation "B" => ball (0 : E3) 1
local notation "L" => Lp ℝ 4 diskVolume
local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem diskAngular.mono {a : Circle → ℝ} {η ε : ℝ} (ha : diskAngular a η)
    (hle : η ≤ ε) : diskAngular a ε := by
  obtain ⟨hb, hc, hd, he⟩ := ha
  exact ⟨fun w => (hb w).trans hle, hc,
    fun t => ⟨(hd t).1.trans hle, (hd t).2.trans hle⟩,
    fun t s => (he t s).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

theorem comparison_from_circle (hdir : diskDirichletL4) (hext : diskExtension)
    (hsch : diskSchauder) {F : E3 → E3 → ℝ} {l d : ℝ}
    (hl : 0 < l)
    (hh : ∀ y ∈ B, ∀ z (b : ℝ), F y (b • z) = |b| * F y z)
    (hF : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ B, ∀ z : E3, ‖z‖ = 1 → ∀ w, ⟪z,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) z w w) (hd : 0 < d) :
    ∃ η > 0, ∃ ρ > 0, ∀ h : ℝ, |h| < ρ →
      ∀ (n : E3) (j : ℂ →ₗᵢ[ℝ] E3) (a : Circle → ℝ),
        ‖n‖ = 1 → (∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, j z = w) →
        Continuous a → diskAngular a η →
        ∃ v : ℝ → E3 → ℝ, comparisonDisks (fun x => F (h • x)) n v d ∧
          (∀ s ∈ Icc (-1 : ℝ) 1, ∀ w : Circle, v s (j w.val) = a w + s) ∧
          ∀ w : Circle, v 0 (j w.val) = a w := by
  obtain ⟨ε, he, he', ρ, hr, hr', hclass⟩ := comparison_classical hsch hl hh hF hell hd
  have hb : (0 : E3) ∈ B := mem_ball_self one_pos
  obtain ⟨δ, hδ, hsol⟩ := comparison_uniform (F := F) hdir
    (fun n hn => hF 0 hb n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))) hl (hell 0 hb) he
  obtain ⟨η, hη, hlift⟩ := hext δ hδ
  refine ⟨min η ε, lt_min hη he, min ρ δ, lt_min hr hδ, ?_⟩
  intro h hs n j a hn hj ha ha'
  obtain ⟨hs₀, hs₁⟩ := lt_min_iff.mp hs
  obtain ⟨v, p, w, hjet, hv, hp, hw, htrace, hdiff⟩ := hlift a ha (ha'.mono (min_le_left _ _))
  let R := Complex.orthonormalBasisOneI.repr
  let i := j.comp R.symm.toLinearIsometry
  have ho (y) : ⟪n, i y⟫ = 0 := (hj _).mpr ⟨R.symm y, rfl⟩
  obtain ⟨u, g, W, hfamily⟩ := hsol n i hn ho h hs₁ v p w hjet hv hp hw
  have hheight (t : ℝ) (ht : |t| ≤ 1) :
      ‖u t‖ < 1 / 4 ∧ ∃ d, HasDerivAt u d t ∧ ‖d‖ < 1 / 4 := by
    obtain ⟨hu, _, _, ⟨d, hd', hd''⟩, _⟩ := hfamily t ht
    exact ⟨hu.trans_le he', d, hd', hd''.trans_le he'⟩
  obtain ⟨hc, hu, ht⟩ := comparison_trace_height hheight
  let U := fun t => u t + ContinuousMap.const K t
  have hrim (t) (ht' : |t| ≤ 1) (z : Circle) : U t (diskRim z) = a z + t := by
    have H := (hfamily t ht').2.2.2.2.2.1 (diskRim z) (by simp [diskRim])
    exact H.trans (congrArg (· + t) (htrace z))
  refine comparison_disks_of_trace (u := fun t => diskValue (U t)) hh hF
    (hs₀.trans_le (hr'.trans (by norm_num))) hn hj ?_ hc hu ht ?_
  · intro s hs' z
    have hm := (diskRim z).property
    change diskValue (U s) (diskRim z).val = _
    rw [diskValue, dite_eq_left hm]
    exact hrim s (abs_le.mpr hs') z
  · intro s hs'
    have hst : |s| ≤ 1 := abs_le.mpr ⟨hs'.1.le, hs'.2.le⟩
    obtain ⟨h₁, h₂, _, _, _, _, h₃, h₄⟩ := hfamily s hst
    refine hclass n i h s a hn ho hs₀.le hst ha (ha'.mono (min_le_right _ _))
      (U s) (g s) (W s) h₄ (hrim s hst) ?_ (h₂.le.trans (he'.trans (by norm_num))) ?_
    · intro y
      simp only [U, ContinuousMap.add_apply, ContinuousMap.const_apply, add_sub_cancel_right]
      rw [← Real.norm_eq_abs]
      exact ((u s).norm_coe_le_norm y).trans h₁.le
    · intro y z
      refine (h₃ y z).trans ?_
      have he₁ : ε ≤ 1 := he'.trans (by norm_num)
      linarith [hdiff y z, mul_le_mul_of_nonneg_right he₁ (Real.sqrt_nonneg (dist y z))]

end RemovableSingularityLean.RemovalCriteria
