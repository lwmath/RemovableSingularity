/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxRayIntegrable
public import RemovableSingularityLean.IntrinsicFlux.FluxRayRectangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integrated divergence on a stopped fan

§5. Use the four-term identity on
each ray, including the endpoints of the closed angular interval.
The half-open cell gives the same integral by slicing.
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

theorem flux_ray_cell {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {F : E3 → E3 → ℝ} {m L : ℝ}
    (hflow : ∀ {B : Q → E3 × E3} {I : Set ℝ} {t θ : ℝ},
      MassFlowOn S B I → IsOpen I → t ∈ I → (B (t,θ)).1 ∈ closedBall (0 : E3) (1/2) →
      let a := fun q => fluxRadialA F S (B q).1 (B q).2
      m ≤ a (t,θ) ∧ a (t,θ) ≤ L ∧ ContDiffAt ℝ 1 a (t,θ))
    {β : E3 × E3 → Cov} (hβ : ContDiff ℝ ∞ β) (ε : ℝ) :
    let l := k * cappedRadius S d p / 20
    let τ := fluxClosedStop (T p)
    let I := fluxParams S P d k p (A p)
    let a := fun q => fluxRadialA F S (A p q).1 (A p q).2
    let x := fluxTestDensity (A p) a f l
    let y := fluxDefectDensity (A p) a f l
    let z := fluxTurningDensity (A p) ν β f l ε
    let r := fluxRadialDensity F S (A p) ν β f l ε
    let w := fluxRayEnd (A p) a f l
    let u := fun θ => w (τ θ,θ)
    let v := fun θ => w (l,θ)
    IntegrableOn r I →
    (∀ q ∈ I, m ≤ a q ∧ a q ≤ L) ∧
    (∀ θ ∈ Icc (-π) π, m ≤ a (τ θ,θ) ∧ a (l,θ) ≤ L) ∧
    IntegrableOn x I ∧ IntegrableOn y I ∧ IntegrableOn z I ∧
    IntervalIntegrable u volume (-π) π ∧ IntervalIntegrable v volume (-π) π ∧
    (∫ q in I, x q) + (∫ q in I, y q) + (∫ q in I, z q) + (∫ q in I, r q) =
      (∫ θ in -π..π, u θ) - ∫ θ in -π..π, v θ := by
  intro l τ I a x y z r w u v hr
  obtain ⟨hl,b,hb,hm,⟨R,hR⟩,h⟩ :=
    flux_ray_rectangle hs hproper ho hd hd' hk hK hsel hp hν hf hG hsmall hGauss hflow
  let J := Icc l b ×ˢ Icc (-π) π
  obtain ⟨_,hsub,hfib⟩ := flux_turn_fubini hs hproper ho hd hk hsel hp
  have hi : I ⊆ J := hsub b hm
  obtain ⟨hx,hy,hz,hw⟩ := flux_ray_integrable (A := A p) (a := a) (ν := ν) (f := f)
    (b := b) hl hβ ε hR (fun q hq => by
      obtain ⟨hA,hN,_,_,ha,_,hj,_⟩ := h q hq
      exact ⟨hA,hN,ha,hj⟩)
  have hc : ContinuousOn τ (Icc (-π) π) := (flux_turn_continuous hs hproper ho hd hk hsel hp).2.2.1
  have hu' (θ) (hθ : θ ∈ Icc (-π) π) : (τ θ,θ) ∈ J := ⟨Ioo_subset_Icc_self (hm hθ),hθ⟩
  have hv' (θ) (hθ : θ ∈ Icc (-π) π) : (l,θ) ∈ J := ⟨left_mem_Icc.mpr hb.1.le,hθ⟩
  have hπ := neg_le_self Real.pi_pos.le
  have hu : IntervalIntegrable u volume (-π) π :=
    (hw.comp (hc.prodMk continuousOn_id) (fun θ hθ => hu' θ hθ)).intervalIntegrable_of_Icc hπ
  have hv : IntervalIntegrable v volume (-π) π :=
    (hw.comp (continuousOn_const.prodMk continuousOn_id)
      (fun θ hθ => hv' θ hθ)).intervalIntegrable_of_Icc hπ
  have hx' : IntegrableOn x I := hx.mono_set hi
  have hy' : IntegrableOn y I := hy.mono_set hi
  have hz' : IntegrableOn z I := hz.mono_set hi
  refine ⟨fun q hq => ⟨(h q (hi hq)).2.2.1,(h q (hi hq)).2.2.2.1⟩,
    fun θ hθ => ⟨(h _ (hu' θ hθ)).2.2.1,(h _ (hv' θ hθ)).2.2.2.1⟩,
    hx',hy',hz',hu,hv,?_⟩
  let g := fun q => x q + y q + z q + r q
  have hg : IntegrableOn g I := ((hx'.add hy').add hz').add hr
  have hxy : IntegrableOn (fun q => x q + y q) I := hx'.add hy'
  have hxyz : IntegrableOn (fun q => x q + y q + z q) I := hxy.add hz'
  rw [← integral_add hx' hy', ← integral_add hxy hz',
    ← integral_add hxyz hr, ← intervalIntegral.integral_sub hu hv]
  refine (hfib g hg).trans ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hπ]
  intro θ hθ
  have ht := hm hθ
  have hj : MapsTo (fun t => (t,θ)) (Icc l (τ θ)) J :=
    fun _ h => ⟨⟨h.1,h.2.trans ht.2.le⟩,hθ⟩
  have hline : LipschitzOnWith 1 (fun t : ℝ => (t,θ)) (Icc l (τ θ)) := by
    intro t _ s _
    simp [Prod.edist_eq]
  exact flux_ray_identity (F := F) (S := S) (A := A p) (f := f) hl ht.1.le
    (hR.comp hline hj) ν β ε (fun t ht => (h _ (hj ht)).2.2.2.2.1)
    (fun t ht => (h _ (hj ht)).2.2.2.2.2)

end RemovableSingularityLean.IntrinsicFlux
