/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnTest
public import RemovableSingularityLean.IntrinsicFlux.FluxRadialDensity
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnOrientation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# The radial contribution and the signed boundary of one cell

§5. Subtract the exterior derivative from the signed
density using the orientation on the full fan. Stokes moves this
derivative to the terminal trace minus the inner trace. The product
rule contributes the test term with the same orientation.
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

open scoped RealInnerProductSpace
local notation "D" => fderiv ℝ

/-- Terminal minus inner trace before multiplication by the orientation. -/
@[expose] noncomputable def fluxTurnBoundary (A : Q → E3 × E3) (ν : E3 → E3)
    (B : Data → Cov) (f : E3 → ℝ) (l : ℝ) (T : ℝ → ℝ) : ℝ → ℝ :=
  let X := fun z => (A z).1
  let N := ν ∘ X
  let e := fun z => fluxOrientedFrame (N z) (A z).2
  let W := fun z => f (X z) ^ 2 • B ((X z,N z),e z)
  fluxTraceDifference W N l (fluxClosedStop T)

theorem flux_stokes_cell {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f) {B : Data → Cov} (hB : ContDiff ℝ ∞ B)
    {F : E3 → E3 → ℝ} {β : E3 × E3 → Cov} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let l := k * R S d p / 20
    let I := fluxParams S P d k p (A p)
    let X := fun z => (A p z).1
    let e := fun z => fluxOrientedFrame (ν (X z)) (A p z).2
    let j := fluxPolarDensity (A p)
    let v := fun q => fluxSignedDensity F S (A p) ν B β f l q * j q
    let w := fluxTurnTest (A p) ν B f
    let r := fluxRadialDensity F S (A p) ν β f l ε
    let g := fluxTurnBoundary (A p) ν B f l (T p)
    (∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      ⟪D X q (0,1),e q 1⟫ = ε * j q ∧ q.1/2 ≤ j q) →
    IntegrableOn v I → IntegrableOn w I →
    IntegrableOn r I ∧ IntervalIntegrable g volume (-π) π ∧
      (∫ q in I, r q) = (∫ q in I, v q) - ε * ((∫ θ in -π..π, g θ) - ∫ q in I, w q) := by
  intro l I X e j v w r g hor hv hw
  let N := ν ∘ X
  let H₀ := fun z => B ((X z,N z),e z)
  let W := fun z => f (X z) ^ 2 • H₀ z
  let Y := fluxParameterWedge W N
  obtain ⟨hi,hg,he⟩ := flux_joint_stokes hs hproper ho hd hd' hk hK hsel hp hν hf hB
  have hY : IntegrableOn Y I := hi
  have hP : IntegrableOn (fun q => v q - ε * (Y q - w q)) I :=
    hv.sub ((hY.sub hw).const_mul ε)
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp.1).1)) (by norm_num)
  have h : r =ᵐ[volume.restrict I] fun q => v q - ε * (Y q - w q) := by
    filter_upwards [ae_restrict_mem (flux_turn_fubini hs hproper ho hd hk hsel hp).1] with q hq
    have ht : q.1 ∈ Ioo 0 (2*d) := ⟨hl.trans hq.1.1.1,hq.1.1.2⟩
    obtain ⟨hJ,hj⟩ := hor q ht
    have hh : Y q - w q = f (X q)^2 * fluxParameterWedge H₀ N q :=
      sub_sub_cancel _ _
    rw [hh]
    exact flux_radial_density B β f l hε ((half_pos ht.1).trans_le hj) hJ
  refine ⟨hP.congr h.symm,hg,(integral_congr_ae h).trans ?_⟩
  have he' : (∫ q in I, Y q) = ∫ θ in -π..π, g θ := he
  have hdif : IntegrableOn (fun q => Y q - w q) I := hY.sub hw
  rw [integral_sub hv (hdif.const_mul ε), integral_const_mul, integral_sub hY hw, he']


end RemovableSingularityLean.IntrinsicFlux
