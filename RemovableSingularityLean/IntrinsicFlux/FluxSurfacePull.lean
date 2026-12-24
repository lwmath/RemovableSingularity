/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSurfaceColumns
public import RemovableSingularityLean.IntrinsicFlux.FluxRayIdentity
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDifferential
import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import Mathlib.Tactic.Ring

/-!
# The two signed densities on the exterior

§5. Use the actual incoming direction
off the terminal graph, the intrinsic test gradient and the derivative
of the prescribed normal on the surface. The two orientation factors
in the turning expression have product one.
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

/-- The signed radial derivative in the main flux inequality. -/
@[expose] noncomputable def fluxSurfaceTest (F : E3 → E3 → ℝ) (S : Set E3)
    (s f : E3 → ℝ) (x : E3) : ℝ :=
  let e := fluxDirection S s x
  2 * f x * fluxRadialA F S x e / s x * ⟪gapBaseGradient S f x,e⟫

/-- The signed integrand in the turning lemma, in surface measure. -/
@[expose] noncomputable def fluxSurfaceTurn (S : Set E3) (ν : E3 → E3)
    (β : E3 × E3 → Cov) (s f : E3 → ℝ) (x : E3) : ℝ :=
  let v := tubeCross (ν x) (fluxDirection S s x)
  f x ^ 2 * β (x,ν x) (svShape S ν x v) / s x

theorem flux_surface_pull {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    {G : ℝ} (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0 : E3) (1/2) → massGauss S x ≤ G)
    {f : E3 → ℝ} (hf : LocallyLipschitzOn S f)
    (F : E3 → E3 → ℝ) (β : E3 × E3 → Cov) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    let I := fluxParams S P d k p (A p)
    let X := fun q => (A p q).1
    let s := fluxRadius S P d k
    let l := k * cappedRadius S d p / 20
    let a := fun q => fluxRadialA F S (X q) (A p q).2
    let j := fluxPolarDensity (A p)
    (∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      D X q (1,0) = (A p q).2 ∧
      D X q (0,1) = (ε * j q) • tubeCross (ν (X q)) (A p q).2) →
    ∀ᵐ q ∂volume.restrict I,
      fluxSurfaceTest F S s f (X q) * j q = fluxTestDensity (A p) a f l q ∧
      fluxSurfaceTurn S ν β s f (X q) * j q = fluxTurningDensity (A p) ν β f l ε q := by
  intro I X s l a j hor
  have hh := flux_turn_differential hs hproper ho hd hd' hk hK hsel hp hν hG hsmall hGauss hf
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨⟨_,_,δ,hδ,_,_,_,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have hi : IsSigmaCompact I := flux_params_sigma hs hp.1 hk hδ hA
    (fun θ => congrArg Prod.fst (h0 θ))
  have hm : MeasurableSet (massBeforeCut I) := by
    obtain ⟨B,hB,he⟩ := (mass_before_cut hi).1
    exact he ▸ MeasurableSet.iUnion fun n => (hB n).measurableSet
  have hc : I =ᵐ[volume] massBeforeCut I := by
    refine ae_eq_set.mpr ⟨(mass_before_cut hi).2,?_⟩
    rw [sdiff_eq_empty.mpr (show massBeforeCut I ⊆ I from fun _ h => h.1),measure_empty]
  have hcut : ∀ᵐ q ∂volume.restrict I, q ∈ massBeforeCut I := by
    rw [Measure.restrict_congr_set hc]
    exact ae_restrict_mem hm
  filter_upwards [hcut,hh] with q hq h
  obtain ⟨hdif,hX,hs',hx,_⟩ := h
  obtain ⟨hr,hN⟩ := flux_surface_columns (X := X) hs hX hs' (hν _ hx) hdif
  have hθ : q.2 ∈ Ioc (-π) π := hq.1.1.2
  obtain ⟨hT,ht,_,hin,_⟩ := hstop q.2 hθ
  have hq' : q.1 ∈ Ioo l (T p q.2) := by
    rw [← (flux_params_slice hθ hT.2 hl ht).2]
    exact hq
  have ht' := hl.trans hq'.1
  have he : fluxDirection S s (X q) = (A p q).2 :=
    flux_direction_eq (hin q.1 ⟨ht',hq'.2⟩).2
  have hsq : s (X q) = l + q.1 := hq.1.2
  obtain ⟨h₁,h₂⟩ := hor q ⟨ht',hq.1.1.1.2⟩
  constructor
  · rw [fluxSurfaceTest,he,hsq,← h₁,← hr,h₁]
    rfl
  change f (X q)^2 * β (X q,ν (X q))
    (svShape S ν (X q) (tubeCross (ν (X q)) (fluxDirection S s (X q)))) / s (X q) * j q =
    f (X q)^2 * (ε * β (X q,ν (X q)) (D (ν ∘ X) q (0,1))) / (l + q.1)
  rw [hN,h₂,map_smul,map_smul,smul_eq_mul,he,hsq]
  rcases hε with rfl|rfl <;> ring

end RemovableSingularityLean.IntrinsicFlux
