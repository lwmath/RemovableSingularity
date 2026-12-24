/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRateShift
public import RemovableSingularityLean.IntrinsicFlux.FluxHitDefect
import RemovableSingularityLean.IntrinsicFlux.FluxDefectCombine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Ring

/-!
# Defect of a turn on the level of the shifted radius

§5, turn-defect. The integral of the continuous rate
and the sum of all intervening jumps are truncated together. The
jump function is chosen before the test and the set of regular
levels. The estimate holds also on truncated arcs with missing
terms set to zero.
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

/-- Defect with the continuous rate and the repeated jump sum. -/
@[expose] noncomputable def fluxTurnDefect (S : Set E3) (s : E3 → ℝ)
    (F : ℝ → E3 → E3 → Prop) (J : E3 → ℝ≥0∞) (x : E3) : ℝ≥0∞ :=
  min 1 (fluxShiftIntegral F s (fluxTurnRate S s) x + J x)

theorem flux_turn_defect {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    let μ := (surfaceMeasure E3).restrict (fluxOmega S P d k)
    let w := fluxHitJump A T ε b c L g
    ∃ J : E3 → ℝ≥0∞, Measurable J ∧
      (∀ i r x, x ∈ Ioo 0 (L i r) → J (g i (r,x)) =
        fluxShiftCost (fun j => L j r) (FluxArcNext L g r) (2*π*r) (w r) i x) ∧
      ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
        ∀ {B : Set ℝ}, FluxShiftAvailable V d L g B →
        (∀ r ∈ B, FluxArcBound L g f (fun x => E ‖gapBaseGradient S f x‖) r) →
        let D₁ := fluxTurnDefect S s (FluxShiftRel L g B) J
        let J₀ := fluxTraceSum Z A T (fun x => f x ^ 2 / s x)
        let c₀ := E (2*π)
        let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
        let C₀ := 2 * (c₀^2 + 1) * (2 * (D₀ + 1) + (E 14)^2 * c₀^2)
        let W := ∫⁻ y in S, fluxEnergy S f y ∂surfaceMeasure E3
        let R := (2*C₀ + 4*c₀^2)*W + (4*E svAreaFactor*c₀)*J₀
        AEMeasurable D₁ μ ∧ (∫⁻ x, (E |f x| * D₁ x / E (s x))^2 ∂μ) ≤ R ∧ R < ⊤ := by
  intro Z s μ w
  obtain ⟨J,hJ,hval,hjump⟩ := flux_hit_defect hs hproper ho hd hd' hk hK hsel hν
    hG hsmall hGauss ha
  refine ⟨J,hJ,hval,?_⟩
  intro f hl hf B hb hbound D₁ J₀ c₀ D₀ C₀ W R
  obtain ⟨hi,hi'⟩ := flux_turn_rate_shift hs hproper ho hd hd' hk hK hsel hG hsmall hGauss
    ha hb hl hf hbound
  have hr : AEMeasurable s μ := flux_shift_radius_measurable hs hsel.1 d k
  have hm : AEMeasurable (fun x => |f x|) μ :=
    (hl.continuousOn.mono (show fluxOmega S P d k ⊆ S from fun _ h => h.1)).abs.aemeasurable
      (measurableSet_fluxOmega hs hsel.1)
  have hy : AEMeasurable (fun x => (E |f x| * min 1 (J x) / E (s x))^2) μ :=
    ((hm.ennreal_ofReal.mul (aemeasurable_const.min hJ.aemeasurable)).div hr.ennreal_ofReal).pow_const 2
  refine ⟨aemeasurable_const.min (hi.add hJ.aemeasurable),?_,?_⟩
  · refine (flux_defect_combine (a := fun x => E |f x|) (s := fun x => E (s x))
      (J := J) hy hi' (hjump hl hf)).trans_eq ?_
    unfold R C₀ D₀ W c₀ J₀ Z s
    ring
  have hb' (x) (hx : x ∈ S) (hne : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
    (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hne)
  have hj : J₀ < ⊤ := (flux_crossing_bound hs hproper ho hd hk hsel hl hb').2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
  have hw : W < ⊤ := (htest hl hb').2.2.2.2.2.2.2.2.1
  unfold R C₀ D₀ c₀
  finiteness

end RemovableSingularityLean.IntrinsicFlux
