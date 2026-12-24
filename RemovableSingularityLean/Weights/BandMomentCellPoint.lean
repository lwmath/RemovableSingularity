/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellDerivative
public import RemovableSingularityLean.Weights.BandMomentCellInterior
public import RemovableSingularityLean.Weights.BandMomentKernelSign
import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
import RemovableSingularityLean.IntrinsicFlux.FluxTurnDifferential
import Mathlib.Tactic.Ring

/-!
# The signed boundary layer in surface coordinates

§7. The physical flux is multiplied by the area
normalization exactly once, before applying the angular formula.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

local notation "D" => fderiv ℝ

private theorem band_moment_cell_tangent (hs : embedded_surface S) {x : E3} (hx : x ∈ S)
    {ν : E3 → E3} (hν : ContinuousWithinAt ν S x ∧ ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (u : E3 → ℝ) : ⟪ν x,gapBaseGradient S u x⟫ = 0 := by
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx hν.1 hν.2
  rw [he.self_of_nhdsWithin hx]
  have hn := norm_gapBaseNormal hs hx
  have ht : ⟪gapBaseNormal S x x,gapBaseGradient S u x⟫ = 0 := by
    rw [gapBaseGradient,NormedSpace.normalize_eq_self_of_norm_eq_one hn]
    exact tube_proj_tangent hn _
  rcases tube_local_shape hs hx hg with ⟨h,_⟩|⟨h,_⟩
  · rwa [h] at ht
  rw [h,inner_neg_left,neg_eq_zero] at ht
  exact ht

private theorem band_moment_cell_product {n v G : E3} {ε j a t : ℝ} (Y : E3)
    (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪n,v⟫ = 0)
    (hG : ⟪n,G⟫ = 0) (hε : ε = 1 ∨ ε = -1)
    (h₁ : ⟪G,v⟫ = -a) (h₂ : ⟪G,(ε*j) • tubeCross n v⟫ = a*t) (f z : ℝ) :
    let B := (ε*z) • tubeCross n (f^2 • Y)
    (-(f^2 * z) * ⟪Y,G⟫ * j) =
      a * (⟪B,(ε*j) • tubeCross n v⟫ + ⟪B,v⟫ * t) := by
  intro B
  rw [mul_assoc,band_moment_kernel_sign Y hn hv ho hG hε h₁ h₂,inner_add_right]
  simp only [B,← tubeCrossL_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem band_moment_cell_point {F : E3 → E3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hh : ∀ y ∈ ball (0:E3) 1, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hF : ∀ y ∈ ball (0:E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))
    (hell : ∀ y ∈ ball (0:E3) 1, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      a * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0:E3) (1/4)) {G : ℝ}
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    {p : E3} (hp' : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S, ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (hpos : ∀ x ∈ S, 0 < ‖x‖)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hor : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      let X := fun z => (A p z).1
      D X q (1,0) = (A p q).2 ∧
      D X q (0,1) = (ε * fluxPolarDensity (A p) q) • tubeCross (ν (X q)) (A p q).2 ∧
      q.1/2 ≤ fluxPolarDensity (A p) q)
    {f u : E3 → ℝ} (hf : LocallyLipschitzOn S f) (hu : LocallyLipschitzOn S u)
    {n : ℕ} (he : ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ),
      u (A p (t,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) t)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ ∞ φ) (η t : ℝ) (Y : E3 → E3) (b : E3 → ℝ) :
    let ψ := bandPsi φ η t
    let s := fluxRadius S P d k
    let r := fluxAdjustedRadius F S P d k
    let z := fun x => ψ (r x) / ψ (s x) - 1
    let a := bandMomentDefect S Y b (fun x => f x^2)
    let e := bandMomentDefect S Y b (fun x => f x^2 * (1 + z x))
    let g := bandMomentDefect S Y b (fun x => f x^2 * (1 + u x * z x))
    let w := fun x => svAreaFactor * (g x - (a x + u x * (e x - a x)))
    let l := k * R S d p / 20
    let τ := fluxClosedStop (T p)
    let X := fun q => (A p q).1
    let v := fun q => (A p q).2
    let η' := fun q : Q => l + q.1
    let ρ := fun q => ψ (η' q * exp (fluxRadiusCut (q.1/l) * fluxIntrinsicRatio F S (X q) (v q))) /
      ψ (η' q) - 1
    let B := fun q => (ε * ρ q) • tubeCross (ν (X q)) (f (X q)^2 • (svAreaFactor • Y (X q)))
    ∀ᵐ q ∂volume.restrict (fluxParams S P d k p (A p)), w (X q) * fluxPolarDensity (A p) q =
      bandMomentKernel l n (τ q.2 - q.1) *
        (⟪B q,D X q (0,1)⟫ + ⟪B q,D X q (1,0)⟫ * deriv τ q.2) := by
  intro ψ s r z a' e g w l τ X v η' ρ B
  have hν' := fun x (hx : x ∈ S ∩ closedBall (0:E3) (1/2)) => hν x hx.1
  obtain ⟨hl,hτ,hi⟩ := band_moment_cell_interior hs hp ho hd hk hsel hp'
  have hu' := flux_turn_differential hs hp ho hd hd' hk hK hsel hp' hν' hG hsmall hGauss hu
  have hf' := flux_turn_differential hs hp ho hd hd' hk hK hsel hp' hν' hG hsmall hGauss hf
  filter_upwards [hi,hu',hf'] with q hq h₁ h₂
  obtain ⟨hθ,hq',hd'',ht,hsq,hv,hcut⟩ := hq
  obtain ⟨hdu,hX,hnear,hx,hframe,_⟩ := h₁
  have hn : ‖ν (X q)‖ = 1 := mem_sphere_zero_iff_norm.mp hframe.1.1.1.2
  have he' : ‖(A p q).2‖ = 1 := hframe.1.2.1 0
  have horth : ⟪ν (X q),(A p q).2⟫ = 0 := hframe.2 0
  have h₃ := band_moment_cell_tangent hs hx.1 (hν _ hx.1) u
  obtain ⟨hr,ha'⟩ := band_moment_cell_columns (X := X) hs hX hnear (hν _ hx.1)
    hdu hl hτ ht hθ hq' he
  obtain ⟨hr',ha'',_⟩ := hor q ⟨hl.trans hq'.1,hd''⟩
  rw [hr'] at hr
  rw [ha''] at ha'
  have hcell : bandMomentCell S P V d k T A (X q) :=
    ⟨p,hp',q.2,Ioo_subset_Ioc_self hθ,q.1,⟨hl.trans hq'.1,hq'.2⟩,rfl⟩
  obtain ⟨u',hu'',he''⟩ := band_moment_cell_profile ha hh hF hell hs hd hk hK hsel hc η t _ hcell
  have hz : DifferentiableWithinAt ℝ z S (X q) :=
    (hu''.differentiableAt (by decide)).differentiableWithinAt.congr_of_eventuallyEq
      he'' (he''.self_of_nhdsWithin hx.1)
  have heq : z (X q) = ρ q := by
    change ψ (s (X q) * exp (fluxCoreWeight S P d k (X q) *
      fluxIntrinsicRatio F S (X q) (fluxDirection S s (X q)))) / ψ (s (X q)) - 1 = _
    change s (X q) = l + q.1 at hsq
    rw [hv,hcut,hsq]
  have hw : w (X q) = -(f (X q)^2 * z (X q)) * ⟪svAreaFactor • Y (X q),
      gapBaseGradient S u (X q)⟫ :=
    band_moment_cell_derivative hs hx.1 (hpos _ hx.1) h₂.1 hdu hz Y b
  rw [hw,heq,hr',ha'']
  exact band_moment_cell_product _ hn he' horth h₃ hε hr ha' _ _

end RemovableSingularityLean.Weights
