/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitSurface
public import RemovableSingularityLean.IntrinsicFlux.FluxHitGradient
public import RemovableSingularityLean.IntrinsicFlux.FluxHitBudget
public import RemovableSingularityLean.IntrinsicFlux.FluxHitRemainder
import Mathlib.Tactic.Linarith

/-!
# The jump contribution to the defect of a turn

§5. The measurable jump sum is chosen independently
of the test. Its truncated square costs the weighted jump mass
and one gradient energy, with no bound on the number of hits.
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

theorem flux_hit_defect {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g) :
    let Z := fluxContributing S P V d k
    let s := fluxRadius S P d k
    let J := fluxHitJump A T ε b c L g
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    ∃ W : E3 → ℝ≥0∞, Measurable W ∧
      (∀ i r x, x ∈ Ioo 0 (L i r) → W (g i (r,x)) =
        fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (J r) i x) ∧
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
        (∫⁻ x, (E |f x| * min 1 (W x) / E (s x))^2 ∂μ) ≤
          E svAreaFactor * (2 * (E (2*π) * fluxTraceSum Z A T (fun x => f x ^ 2 / s x))) +
            2 * (E (2*π)^2 * ∫⁻ x in S, fluxEnergy S f x ∂surfaceMeasure E3) := by
  intro Z s J μ
  obtain ⟨W,hW,he⟩ := flux_hit_surface hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha
  refine ⟨W,hW,he,?_⟩
  intro f hl hf
  have hb' (x) (hx : x ∈ S) (hne : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hne)
  have hcopy := hsel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hcopy
  obtain ⟨_,_,hlip,hcomp,_⟩ := htest hl hb'
  obtain ⟨B,hb,hbound⟩ := flux_arc_bound hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hlip
  obtain ⟨D₀,hD,hmajor,hdint⟩ := flux_hit_gradient hs hproper ho hsel ha hb hd hlip hcomp hf
  let Y := fun x => (E |f x| * min 1 (W x) / E (s x))^2
  let H₀ := fun x => 2 * (D₀ x / E (s x))^2
  let Q₀ := fun x => Y x - H₀ x
  have hr : AEMeasurable s μ := flux_shift_radius_measurable hs hsel.1 d k
  have hm : AEMeasurable (fun x => |f x|) μ :=
    (hl.continuousOn.mono (show fluxOmega S P d k ⊆ S from fun _ h => h.1)).abs.aemeasurable
      (measurableSet_fluxOmega hs hsel.1)
  have hy : AEMeasurable Y μ := ((hm.ennreal_ofReal.mul
    (aemeasurable_const.min hW.aemeasurable)).div hr.ennreal_ofReal).pow_const 2
  have hh : AEMeasurable H₀ μ :=
    aemeasurable_const.mul ((hD.div hr.ennreal_ofReal).pow_const 2)
  have hbuf (x) (hx : x ∈ S) (hn : Q₀ x ≠ 0) : closedBall x (13/4*d) ⊆ V := by
    refine hb' x hx fun hz => hn ?_
    simp [Q₀,Y,hz]
  have hq := flux_hit_budget hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hl hb'
    hbuf (hy.sub hh)
  have he' := flux_hit_remainder hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hb hbound hb'
  have hsum : (∫⁻ x, Y x ∂μ) ≤ (∫⁻ x, Q₀ x ∂μ) + ∫⁻ x, H₀ x ∂μ := by
    rw [← lintegral_add_right' _ hh]
    exact lintegral_mono fun x => le_tsub_add
  refine hsum.trans (add_le_add (hq ?_) ?_)
  · filter_upwards [he'] with r h
    intro i x hx
    unfold Q₀ Y H₀
    rw [he i r x hx]
    exact h i x hx _ (hmajor _)
  unfold H₀
  rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  exact mul_le_mul_right hdint _

end RemovableSingularityLean.IntrinsicFlux
