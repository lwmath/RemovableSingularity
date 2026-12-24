/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalJump
public import RemovableSingularityLean.IntrinsicFlux.FluxCoreSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Positivity

/-!
# The two boundary terms of the selected cells

§5. Apply Young to the mixed jump and use the
trace estimate at the moving curvature scale. Charge the core
term to the circle integral. Both comparisons use the same
selection and the same normalization of surface area.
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
local notation "D" => fderiv ℝ

local notation "μ" => surfaceMeasure E3

theorem flux_boundary_sum {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) {B : Data → Cov} (hB : ContDiff ℝ ∞ B)
    {M : ℝ} (hm : 0 < M) (hM : ∀ p ∈ fluxFrames, ‖B p‖ ≤ π*M ∧ ‖fluxAngularD B p‖ ≤ 2*M)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    ∀ ε : Z → ℝ, (∀ p, ε p = 1 ∨ ε p = -1) →
    (∀ p : Z, ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let X := fun z => (A p z).1
      D X q (1,0) = (A p q).2 ∧
      D X q (0,1) = (ε p * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2) →
    let s := fluxRadius S P d k
    let l := fun p => k * cappedRadius S d p / 20
    let g := fun p : Z => fluxTurnBoundary (A p) ν B f (l p) (T p)
    let W := ∫⁻ y in S, fluxEnergy S f y ∂μ
    let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
    ∀ u ∈ Ioc (0 : ℝ) (1/4), ∀ δ : ℝ, 0 < δ →
    E svAreaFactor * E |∑' p : Z, ε p * ∫ θ in -π..π, g p θ| ≤
      (E ((2*(π*M)) ^ 2 / (4 * δ)) *
          (E (4/(u/4)) * ∫⁻ y in S, fluxStarEnergy S s f u y ∂μ) +
        E svAreaFactor * (E δ * fluxTraceSum Z A T (fun x => f x ^ 2 / s x))) +
        E ((π*M) * (k/5)) * (D₀ * W) := by
  intro Z ε hε hor s l g W D₀ u hu δ hδ
  let b := fun p : Z => fluxBoundaryValue (A p) ν B f (fluxClosedStop (T p))
  let c := fun p : Z => fluxBoundaryValue (A p) ν B f (fun _ => l p)
  let Y := fun (v : Z → ℝ → ℝ) => ∑' p : Z, ε p * ∫ θ in -π..π, v p θ
  have ht := flux_terminal_jump hs hproper ho hd hd' hk hK hsel hν hf hB hm
    (fun p hp => (hM p hp).2) hbuf ε hε hor
  have hc := flux_core_sum hs hproper ho hd hd' hk hK hsel hν f (M := π*M) (by positivity)
    (fun p hp => (hM p hp).1) ε hε
  have hz : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hz.fintype
  have he : Y g = Y b - Y c := by
    unfold Y
    simp only [tsum_fintype,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    obtain ⟨hb,hc',h⟩ := flux_boundary_split hs hproper ho hd hd' hk hK hsel p.property hν hf hB
    have hg : g p = fun θ => b p θ - c p θ := funext h
    rw [hg,← mul_sub]
    exact congrArg (ε p * ·) (intervalIntegral.integral_sub hb hc')
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hstar,_,htest⟩ := hsel
  obtain ⟨_,hyoung,_,_,_,_,_,_,_,_,_,_,_,hcircle,_⟩ := htest hf hbuf
  have hy := hyoung (C := 2*(π*M)) (by positivity) hδ
  have hw := hstar u hu hf
  change E svAreaFactor * E |Y g| ≤ _
  rw [he,← Real.eNorm_eq_ofReal_abs]
  refine (mul_le_mul_right eNorm_sub_le _).trans ?_
  rw [mul_add,Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs]
  refine add_le_add ((mul_le_mul_right (ht.trans hy) _).trans ?_)
    ((mul_le_mul_right hc _).trans ?_)
  · rw [mul_add,mul_left_comm]
    exact add_le_add (mul_le_mul_right hw _) le_rfl
  rw [mul_left_comm]
  exact mul_le_mul_right hcircle _

end RemovableSingularityLean.IntrinsicFlux
