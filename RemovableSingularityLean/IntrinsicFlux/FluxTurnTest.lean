/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxJointStokes
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDifferential
public import RemovableSingularityLean.IntrinsicFlux.FluxTestColumns
public import RemovableSingularityLean.IntrinsicFlux.FluxTestWedge
import Mathlib.Tactic.Positivity

/-!
# The test derivative on a selected cell

§5. Work on the actual half-open parameter domain.
The energy majorant vanishes outside the support of the test after
restriction to its nonzero set. The angular speed occurs once.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory
open scoped Real NNReal ContDiff

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ

open Metric RemovalCriteria LocalGeometry OneSidedCurvature
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "R" => cappedRadius

open scoped ENNReal
local notation "E" => ENNReal.ofReal

/-- The polar coefficient contributed by the derivative of the squared test. -/
@[expose] noncomputable def fluxTurnTest (A : Q → E3 × E3) (ν : E3 → E3)
    (B : Data → Cov) (f : E3 → ℝ) : Q → ℝ :=
  let X := fun z => (A z).1
  let N := ν ∘ X
  let e := fun z => fluxOrientedFrame (N z) (A z).2
  fluxTestWedge (f ∘ X) (fun z => B ((X z,N z),e z)) N

theorem flux_turn_test {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) {B : Data → Cov} (hB : ContDiff ℝ ∞ B)
    {M : ℝ} (hM : ∀ y ∈ fluxFrames, ‖B y‖ ≤ M) :
    let I := fluxParams S P d k p (A p)
    let v := fluxTurnTest (A p) ν B f
    AEMeasurable v (volume.restrict I) ∧
    ∀ᵐ q ∂volume.restrict I, (f (A p q).1 = 0 → v q = 0) ∧
      E |v q| ≤ E (2*M) * fluxEnergy S f (A p q).1 * E (fluxPolarDensity (A p) q) := by
  intro I v
  let X := fun z => (A p z).1
  let N := ν ∘ X
  let e := fun z => fluxOrientedFrame (N z) (A p z).2
  let H₀ := fun z => B ((X z,N z),e z)
  let W := fun z => f (X z) ^ 2 • H₀ z
  obtain ⟨⟨b,_,hτ,hreg,_⟩,_⟩ :=
    flux_turn_stokes hs hproper ho hd hd' hk hK hsel hp hν hf hB
  obtain ⟨hm,hsub,_⟩ := flux_turn_fubini hs hproper ho hd hk hsel hp
  have hh := flux_turn_differential hs hproper ho hd hd' hk hK hsel hp hν hG hsmall hGauss hf
  constructor
  · have hc : ContinuousOn (f ∘ X) I := by
      obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
      obtain ⟨_,_,δ,hδ,_,_,_,hA,_⟩ := (hfan p hp).1
      have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1))
        (by norm_num : (0 : ℝ) < 20)
      have hr (q) (hq : q ∈ I) := hA q.1
        ⟨(neg_lt_zero.mpr hδ).trans (hl.trans hq.1.1.1),hq.1.1.2⟩ q.2
      exact hf.continuousOn.comp (fun q hq => (hr q hq).2.fst.continuousAt.continuousWithinAt)
        (fun q hq => (hr q hq).1.1)
    exact (flux_parameter_measurable W N).aemeasurable.sub
      (((hc.aemeasurable hm).pow_const 2).mul (flux_parameter_measurable H₀ N).aemeasurable)
  filter_upwards [ae_restrict_mem hm,hh] with q hq h
  obtain ⟨hdif,hX,hs',hx,he,hu,_⟩ := h
  obtain ⟨hf',hcol⟩ := flux_test_columns hs hX hs' (hν _ hx) hdif
  have hH : DifferentiableAt ℝ H₀ q := (hreg q (hsub b hτ hq)).1.differentiableAt one_ne_zero
  have hc : ‖H₀ q‖ ≤ M := hM _ he
  constructor
  · intro hz
    change fluxTestWedge (f ∘ X) H₀ N q = 0
    rw [flux_test_wedge hf' hH,Function.comp_apply,show f (X q) = 0 from hz,mul_zero,zero_mul]
  have hM' := (norm_nonneg _).trans hc
  have hb := flux_test_wedge_bound hf' hH hc (norm_nonneg _) hu hcol
  have hb' := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_mul' (norm_nonneg _),ENNReal.ofReal_mul (show 0 ≤ 2*M by positivity)] at hb'
  exact hb'


end RemovableSingularityLean.IntrinsicFlux
