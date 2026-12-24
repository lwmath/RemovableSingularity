/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTieRepresentative
public import RemovableSingularityLean.IntrinsicFlux.FluxBoundarySplit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Evaluating the terminal trace with the signed tangent

§5. Differentiate the terminal position using both
polar columns. A common local equation identifies the derivative
of the normal. Multiplication by the orientation converts the
boundary value to the unsigned angular density times a label value.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

theorem flux_boundary_value {A : Q → E3 × E3} {ν : E3 → E3}
    (B : Data → Cov) (f : E3 → ℝ) (τ : ℝ → ℝ) {θ : ℝ} {S : Set E3} {g : E3 → ℝ} :
    let y := fun φ => (A (τ φ,φ)).1
    let x := y θ
    let b := (A (τ θ,θ)).2
    DifferentiableAt ℝ y θ → (∀ᶠ φ in 𝓝 θ, y φ ∈ S) →
    defines_surface_at 2 g S x → ν =ᶠ[𝓝[S] x] gapLocalNormal g →
    fluxBoundaryValue A ν B f τ θ = f x ^ 2 * fluxOneForm B g x b (deriv y θ) := by
  intro y x b hy hS hg he
  have ht : Tendsto y (𝓝 θ) (𝓝[S] x) := tendsto_nhdsWithin_iff.mpr ⟨hy.continuousAt,hS⟩
  have he' : ν ∘ y =ᶠ[𝓝 θ] gapLocalNormal g ∘ y := ht.eventually he
  have hd := (gap_local_normal_eventually hg).self_of_nhds.1.differentiableAt one_ne_zero
  have h : deriv (ν ∘ y) θ = D (gapLocalNormal g) x (deriv y θ) :=
    (he'.deriv_eq).trans (hd.hasFDerivAt.comp_hasDerivAt θ hy.hasDerivAt).deriv
  change f x ^ 2 * B ((x,ν x),fluxOrientedFrame (ν x) b) (deriv (ν ∘ y) θ) = _
  rw [h,he.self_of_nhdsWithin hS.self_of_nhds]
  rfl

theorem flux_tie_value {A : Q → E3 × E3} {ν : E3 → E3}
    (B : Data → Cov) (f : E3 → ℝ) {τ : ℝ → ℝ} {θ ε : ℝ}
    {S : Set E3} {s g : E3 → ℝ} {c : E3}
    (hs : embedded_surface S) (hε : ε = 1 ∨ ε = -1) (ht : DifferentiableAt ℝ τ θ) :
    let q := (τ θ,θ)
    let X := fun z => (A z).1
    let y := fun φ => X (τ φ,φ)
    let x := y θ
    let b := (A q).2
    let j := fluxPolarDensity A q
    DifferentiableAt ℝ X q → (∀ᶠ φ in 𝓝 θ, y φ ∈ S) →
    defines_surface_at 2 g S x → ν =ᶠ[𝓝[S] x] gapLocalNormal g →
    b ∈ fluxIncoming S s x → c ∈ fluxIncoming S s x → b ≠ c →
    D X q (1,0) = b → D X q (0,1) = (ε*j) • tubeCross (ν x) b →
    ⟪c,deriv y θ⟫ = deriv τ θ →
    ε * fluxBoundaryValue A ν B f τ θ = (f x ^ 2 * fluxTieForm B g x b c) * j := by
  intro q X y x b j hX hS hg he hb hc hne h₁ h₂ hd
  have hy : HasDerivAt y (D X q (deriv τ θ,1)) θ :=
    hX.hasFDerivAt.comp_hasDerivAt_of_eq θ (ht.hasDerivAt.prodMk (hasDerivAt_id' _)) rfl
  have hv : deriv y θ = deriv τ θ • b + (ε*j) • tubeCross (gapLocalNormal g x) b := by
    have hu : (deriv τ θ,1) = deriv τ θ • ((1,0) : Q) + (0,1) := by simp
    rw [hy.deriv,hu,map_add,map_smul,h₁,h₂,he.self_of_nhdsWithin hS.self_of_nhds]
  obtain ⟨hb',htb⟩ := flux_incoming_frame hs hg hb
  obtain ⟨hc',htc⟩ := flux_incoming_frame hs hg hc
  have hn := (gap_local_normal_eventually hg).self_of_nhds.2.1
  have hw := flux_tie_tangent hn hb' hc' htb htc hne hε hv hd
  have h := congrArg (fluxOneForm B g x b) hw
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  have hval : fluxBoundaryValue A ν B f τ θ = f x ^ 2 * fluxOneForm B g x b (deriv y θ) :=
    flux_boundary_value B f τ hy.differentiableAt hS hg he
  rw [hval,mul_left_comm,h]
  unfold fluxTieForm
  ring


end RemovableSingularityLean.IntrinsicFlux
