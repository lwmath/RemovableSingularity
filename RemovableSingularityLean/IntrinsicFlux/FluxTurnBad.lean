/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTailSurface
public import RemovableSingularityLean.IntrinsicFlux.FluxNearbyDirections
import RemovableSingularityLean.IntrinsicFlux.FluxRetainedMeasurable
import RemovableSingularityLean.IntrinsicFlux.FluxDiscard
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnCircle
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith

/-!
# Good starting points for the terminal sheet

§5. A single measurable set carries the direction
comparison and the simultaneous circular approximation. Its
complement is controlled by the original energy and the jump
mass, with the displayed dependence on the selection constants.
Retain the integrated defect for this very choice of jump weight.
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

theorem flux_turn_bad {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
        ∀ δ ∈ Ioc (0:ℝ) 1, ∀ a₀ : ℝ, 0 < a₀ →
        let L₀ := E 16 * (E svAreaFactor * J₀ + W) + E (2 * (40/(k*d))^2) * W + (E δ)⁻¹^2 * R
        let e := fluxDirection S s
        let F := FluxShiftRel L g B
        let c := (min (min a₀ (1/32)) (δ^2/185))^2
        AEMeasurable (fun x => (E |f x| * D₁ x / E (s x))^2) μ ∧
        (∫⁻ x, (E |f x| * D₁ x / E (s x))^2 ∂μ) ≤ R ∧
        c ∈ Ioc (0:ℝ) a₀ ∧ ∃ Y : Set E3, MeasurableSet Y ∧
          (∫⁻ x in Yᶜ, E (f x ^ 2 / s x ^ 2) ∂μ) ≤ L₀ ∧ L₀ < ⊤ ∧
          ∀ x ∈ Y,
            let l := 2*π*s x
            let y := fluxShiftPoint F (l,x)
            x ∈ fluxOmega S P d k ∧ x ∈ closure {z ∈ S | f z ≠ 0} ∧
            x ∉ fluxInterface S s ∧ ‖e x‖ = 1 ∧ 0 < s x ∧ D₁ x < E δ ∧
            (∀ z ∈ S, intrinsicEDist S x z ≤ E (c*s x) → z ∉ fluxInterface S s →
              ‖e z - e x‖ < δ) ∧ F l x y ∧ dist y x ≤ 3*s x * (D₁ x).toReal ∧
            ∀ t ∈ Icc 0 l, (∃ z, FluxCircleReach L g B t x z) ∧
              ∀ z, FluxCircleReach L g B t x z →
                dist z (fluxCircle (s x) t x (e x) (tubeCross (ν x) (e x))) ≤
                  3*s x * (D₁ x).toReal := by
  intro Z s μ w
  obtain ⟨J,hJ,hval,hdef⟩ := flux_turn_defect hs hproper ho hd hd' hk hK hsel hν
    hG hsmall hGauss ha
  refine ⟨J,hJ,hval,?_⟩
  intro f hl hf B hb hbound D₁ J₀ c₀ D₀ C₀ W R δ hδ a₀ ha₀ L₀ e F c
  have hdpos := hδ.1
  obtain ⟨hD,hR,hfin⟩ := hdef hl hf hb hbound
  have hr : AEMeasurable s μ := flux_shift_radius_measurable hs hsel.1 d k
  have hΩ : fluxOmega S P d k ⊆ S := fun _ h => h.1
  have hm := measurableSet_fluxOmega (d := d) (k := k) hs hsel.1
  have hw : AEMeasurable (fun x => (E |f x| * D₁ x / E (s x))^2) μ :=
    ((((hl.continuousOn.mono hΩ).abs.aemeasurable hm).ennreal_ofReal.mul hD).div
      hr.ennreal_ofReal).pow_const 2
  have ht := flux_retained_measurable hs hproper ho hd hd' hk hK hsel hG hsmall hGauss
  have hc := flux_turn_circle hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss ha hb hval hf
  obtain ⟨Y,hY,hy,hi⟩ := flux_discard hdpos hm hΩ ht (ae_restrict_mem hm) hD hw hc
  obtain ⟨hu,hnear⟩ := flux_nearby_directions hs hd hk hsel hdpos ha₀
  refine ⟨hw,hR,hu,Y,hY,hi.trans (add_le_add (flux_retained_bound hs hproper ho hd hd' hk hK
    hsel hG hsmall hGauss hl hf) (mul_le_mul_right hR _)),?_,?_⟩
  · have hb' (x) (hx : x ∈ S) (hne : f x ≠ 0) : closedBall x (13/4*d) ⊆ V :=
      (closedBall_subset_closedBall (by linarith only [hd])).trans (hf x hx hne)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
    have hj : J₀ < ⊤ := (htest hl hb').1.2.1
    have hw' : W < ⊤ := (htest hl hb').2.2.2.2.2.2.2.2.1
    have hR' : R < ⊤ := hfin
    unfold L₀
    finiteness
  intro x hx l y
  obtain ⟨hΩ',hsup,hret,hsmall',hpos,hF,hcirc⟩ := hy x hx
  have hclear : closedBall x (6*d) ⊆ V := by
    obtain ⟨z,⟨hz,hn⟩,he⟩ := Metric.mem_closure_iff.mp hsup d hd
    intro q hq
    refine hf z hz hn (mem_closedBall.mpr ((dist_triangle q x z).trans ?_))
    linarith only [hd,he,mem_closedBall.mp hq]
  obtain ⟨hn,hv,hdir⟩ := hnear x hret hclear
  have hlt : D₁ x < 1 := hsmall'.trans_le
    ((ENNReal.ofReal_le_ofReal hδ.2).trans_eq ENNReal.ofReal_one)
  exact ⟨hΩ',hsup,hn,hv,hpos,hsmall',hdir,hF,hcirc hlt⟩

end RemovableSingularityLean.IntrinsicFlux
