/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeShapeDistance
public import RemovableSingularityLean.OneSidedCurvature.TubeBandFixedHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform curvature differences for the normal neighbors

§2 and §6. In units of the original capped
radius the actual extended shape operators agree up to sign and
a vanishing error. The norms of the second fundamental forms differ by a vanishing
error in the same units.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "μ" => surfaceMeasure E3

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_band_shape (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    ∀ c ∈ T, let R := ‖c‖
    0 < R → -Real.log R ≤ 3 * M / 2 →
    let ρ := cappedRadius T (R / 100) c
    Real.exp (-a * J) / 20 ≤ ρ / R →
    closedBall c (R / 20) ⊆ Ω ∩ k →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R →
    c + t • e ∈ T →
    let y := c + t • e
    let B := fun z => gapTangentialShape T (gapBaseNormal T z) z
    (‖B y - B c‖ ≤ ε / ρ ∨ ‖B y + B c‖ ≤ ε / ρ) ∧
      |gapBaseCurvature T y - gapBaseCurvature T c| ≤ ε / ρ := by
  intro T Ω hfin hT hp hstat hstable C₀ ε hε
  obtain ⟨C,K,_,hK,h⟩ := tube_band_fixed_height hN hW he hs hG hk hsub
  let L := 1 + 5 * (K + 1)
  have hL : 0 < L := by unfold L; positivity
  let η := min 1 (ε / (32768 * L))
  have hη : η ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min zero_lt_one (div_pos hε (by positivity)),min_le_left _ _⟩
  have hsmall : η * (32768 * L) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 32768 * L)).mp (min_le_right _ _)
  filter_upwards [h hab hδ hfin hT hp hstat hstable C₀ η hη.1] with M hM
  intro J c hc R hR hlog ρ hσ hball e he' t ht ht' hmem y B
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  let s := ρ / 16384
  have hpos' : 0 < s := by unfold s; positivity
  obtain ⟨i,u,v,_,hn,hi,hu,hv,hu0,hd0,hv0,_,hb,hjet,_⟩ := hM c hc hR hlog hσ hball
    e he' t ht ht' hmem
  obtain ⟨S,U,hS,hU,hSU⟩ := tube_shape_pair hT hpos' hn hi hu hv hu0 hd0 hη
    (hb.1 0 (mem_ball_self (by norm_num))) hjet
  have h0 : c + s • (i 0 + v 0 • e) = y := by
    change v 0 = t / s at hv0
    simp only [map_zero,zero_add,hv0,smul_smul,mul_div_cancel₀ _ hpos'.ne']
    rfl
  rw [h0] at hU
  have hδ' : 0 ≤ L * (η / s) := mul_nonneg hL.le (div_nonneg hη.1.le hpos'.le)
  have hle : 2 * (L * (η / s)) ≤ ε / ρ := by
    apply (le_div_iff₀ hpos).mpr
    rw [show 2 * (L * (η / s)) * ρ = η * (32768 * L) by
      unfold s
      rw [div_div_eq_mul_div,← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hpos.ne']
      ring]
    exact hsmall
  have hl : L * (η / s) ≤ ε / ρ := by linarith only [hle,hδ']
  obtain ⟨hshape,hcurv⟩ := tube_shape_distance hδ' S U hS hU hSU
  exact ⟨hshape.imp (fun H => H.trans hl) (fun H => H.trans hl),hcurv.trans hle⟩

end RemovableSingularityLean.OneSidedCurvature
