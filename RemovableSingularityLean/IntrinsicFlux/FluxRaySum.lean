/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxDefectSum
public import RemovableSingularityLean.IntrinsicFlux.FluxRayCell
public import RemovableSingularityLean.IntrinsicFlux.FluxRayTraceSum
public import RemovableSingularityLean.IntrinsicFlux.FluxRayBalance

/-!
# The divergence inequality for the selected cells

§5. Use ellipticity at the terminal points and
the two bounds for the circle integral and the defect. The signed
test and normal derivative integrals retain their coefficients.
The sum uses parameter measure with one surface area factor.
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

theorem flux_ray_sum {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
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
    {β : E3 × E3 → Cov} (hβ : ContDiff ℝ ∞ β)
    (hm : 0 ≤ m) (hL : 0 ≤ L) (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (13/4*d) ⊆ V) :
    let Z := fluxContributing S P V d k
    ∀ ε : Z → ℝ,
    let s := fluxRadius S P d k
    let l := fun p => k * cappedRadius S d p / 20
    let I := fun p => fluxParams S P d k p (A p)
    let a := fun p q => fluxRadialA F S (A p q).1 (A p q).2
    let x := fun p => fluxTestDensity (A p) (a p) f (l p)
    let z := fun p : Z => fluxTurningDensity (A p) ν β f (l p) (ε p)
    let r := fun p : Z => fluxRadialDensity F S (A p) ν β f (l p) (ε p)
    let J := fluxTraceSum Z A T (fun y => f y ^ 2 / s y)
    let W := ∫⁻ y in S, fluxEnergy S f y ∂μ
    let D₀ := E (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H))
    let C := E L * (D₀ * W)
    (∀ p : Z, IntegrableOn (r p) (I p)) →
    (∀ p : Z, IntegrableOn (x p) (I p) ∧ IntegrableOn (z p) (I p)) ∧ J < ⊤ ∧
    E svAreaFactor * E (m * J.toReal - (∑' p : Z, ∫ q in I p, x p q) -
      (∑' p : Z, ∫ q in I p, z p q)) ≤
      C + C + E svAreaFactor * E |∑' p : Z, ∫ q in I p, r p q| := by
  intro Z ε s l I a x z r J W D₀ C hr
  have hc (p : Z) := flux_ray_cell hs hproper ho hd hd' hk hK hsel p.property hν hf
    hG hsmall hGauss hflow hβ (ε p) (hr p)
  have hcell (p : Z) := (hc p).2.2
  obtain ⟨hu,hj,hv⟩ := flux_ray_trace_sum hs hproper ho hd hk hsel (a := a) (f := f) hm hL
    (fun p => (hc p).2.1) (fun p => (hcell p).2.2.2.1) (fun p => (hcell p).2.2.2.2.1)
  have hy := flux_defect_sum hs hd hk hsel hf hbuf (a := a) hL (fun p => (hcell p).2.1)
    (fun p q hq => by
      obtain ⟨h₁,h₂⟩ := (hc p).1 q hq
      rwa [abs_of_nonneg (hm.trans h₁)])
  have hz : Z.Finite := hsel.1.subset fun _ h => h.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,htest⟩ := hsel
  obtain ⟨hjump,_,_,_,_,_,_,_,_,_,_,_,_,hcircle,_⟩ := htest hf hbuf
  refine ⟨fun p => ⟨(hcell p).1,(hcell p).2.2.1⟩,hjump.2.1,?_⟩
  refine flux_ray_balance hm hu hj ?_ hy ((mul_le_mul_right hv _).trans ?_)
  · let _ := hz.fintype
    simp only [tsum_fintype]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (hcell p).2.2.2.2.2
  rw [mul_left_comm]
  exact mul_le_mul_right hcircle _

end RemovableSingularityLean.IntrinsicFlux
