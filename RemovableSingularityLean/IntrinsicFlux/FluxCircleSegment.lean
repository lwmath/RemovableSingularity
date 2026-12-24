/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleArc
public import RemovableSingularityLean.IntrinsicFlux.FluxCircleLocal
public import RemovableSingularityLean.IntrinsicFlux.FluxCirclePiece
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnRate

/-!
# Circle comparison on each actual level interval

§5. Pull the local frame derivatives back to the
arclength variable. The integral of the continuous rate controls
the change in predicted position, even up to the two endpoints.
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

/-- Prediction at a given remaining time, with the one-sided frame at the ends. -/
@[expose] noncomputable def fluxCirclePrediction (S : Set E3) (d k : ℝ)
    (A : E3 → Q → E3 × E3) (ν : E3 → E3) {Z : Set E3} (ε : Z → ℝ)
    (a : Z → ℝ → ℝ ≃o ℝ) (b : ↥Z × ℕ → ℝ → ℝ) (g : ↥Z × ℕ → Q → E3)
    (r : ℝ) (i : ↥Z × ℕ) (u τ : ℝ) : E3 :=
  let l := k * cappedRadius S d i.1 / 20
  let θ := fluxCircleAngle (a i.1 r) (ε i.1) (b i r)
  let e := (A i.1 (r-l,θ u)).2
  let x := g i (r,u)
  fluxCircle r τ x e (tubeCross (ν x) e)

theorem flux_circle_segment {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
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
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (r : ℝ) (i : ↥(fluxContributing S P V d k) × ℕ) (hl : 0 < L i r)
    (u z : ℝ) (hu : 0 ≤ u) (huz : u ≤ z) (hz : z ≤ L i r) (τ : ℝ) :
    let s := fluxRadius S P d k
    let Y := fluxCirclePrediction S d k A ν ε a b g r i
    E ‖Y z (τ-z) - Y u (τ-u)‖ ≤
      ∫⁻ t in Ioc u z, E (3*r) * fluxTurnRate S s (g i (r,t)) := by
  intro s Y
  let l := k * cappedRadius S d i.1 / 20
  let γ := fun t => g i (r,t)
  let θ := fluxCircleAngle (a i.1 r) (ε i.1) (b i r)
  let e := fun t => (A i.1 (r-l,θ t)).2
  let v := fun t => tubeCross (ν (γ t)) (e t)
  let h := fun t => |fluxError S s (γ t)| + gapBaseCurvature S (γ t)
  obtain ⟨hr,_,_,hθ,hγ,he,hv,harc⟩ :=
    flux_circle_arc hs hproper ho hd hd' hk hK hsel hν ha r i hl
  have hsub : Icc u z ⊆ Icc 0 (L i r) := Icc_subset_Icc hu hz
  refine flux_circle_piece (h := h) (e := e) (w := v) (x := γ) hr huz
    (hγ.mono hsub) (he.mono hsub) (hv.mono hsub) ?_ τ
  intro t ht
  have ht' : t ∈ Ioo 0 (L i r) := ⟨hu.trans_lt ht.1,ht.2.trans_le hz⟩
  obtain ⟨hθ',ht₀,hx,hsx,_,hdγ⟩ := harc t ht'
  change γ t = (A i.1 (r-l,θ t)).1 at hx
  obtain ⟨hsize,F,hF,hdF,herr⟩ :=
    flux_circle_local hs hproper ho hd hd' hk hK hsel hν hG hsmall hGauss i.1.property hθ' ht₀
  change s (γ t) = r at hsx
  rw [← hx] at hdF herr hsize
  have hrt : fluxRadius S P d k (γ t) = r := hsx
  rw [hrt] at herr hsize
  have hc : ContinuousAt (fun y => (r-l,θ y)) t := continuousAt_const.prodMk hθ.continuousAt
  have heq : ∀ᶠ y in 𝓝 t, e y = F 0 (γ y) ∧ v y = F 1 (γ y) := by
    filter_upwards [hc.eventually hF,isOpen_Ioo.eventually_mem ht'] with y hy hy'
    have hxy : γ y = (A i.1 (r-l,θ y)).1 := (harc y hy').2.2.1
    unfold v
    rw [hxy]
    exact ⟨(hy 0).symm,(hy 1).symm⟩
  obtain ⟨he₀,hv₀⟩ := heq.self_of_nhds
  let w := fun m => D (F m) (γ t) (v t)
  have he' : HasDerivAt e (w 0) t :=
    ((hdF 0).hasFDerivAt.comp_hasDerivAt t hdγ).congr_of_eventuallyEq (heq.mono fun _ hy => hy.1)
  have hv' : HasDerivAt v (w 1) t :=
    ((hdF 1).hasFDerivAt.comp_hasDerivAt t hdγ).congr_of_eventuallyEq (heq.mono fun _ hy => hy.2)
  refine ⟨hdγ,hsize,w 0 - (1/r) • v t,w 1 - (-(1/r)) • e t,?_,?_,max_le ?_ ?_⟩
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]
  · unfold w
    rw [hv₀]
    exact herr 0
  unfold w
  rw [hv₀,he₀,neg_smul,← smul_neg]
  exact herr 1

end RemovableSingularityLean.IntrinsicFlux
