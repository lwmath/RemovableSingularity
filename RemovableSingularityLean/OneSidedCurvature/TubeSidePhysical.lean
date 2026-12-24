/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideBand
public import RemovableSingularityLean.OneSidedCurvature.TubeSideDilation
public import RemovableSingularityLean.OneSidedCurvature.TubeSideReturn
import RemovableSingularityLean.OneSidedCurvature.TubeSideDomain
import Mathlib.Tactic.Linarith

/-!
# Neighboring sheets of a single physical surface

§6. Assume that the reference disk
lies in the physical surface and the tube lies in the region of
stationarity and stability. Construct the rescaled positive part
by intersection. Only its original area on the compact subchart
enters the band threshold.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_side_band_physical (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    (L : ℝ)
    {r A Δ : ℝ} (hr : 0 < r) (hA : 0 < A) (hΔ : 0 < Δ)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ ω₀ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ {T Ω : Set E3}, μ (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {ξ D : ℝ}, 0 < ξ → 0 < D → ∀ C₀ : ℝ,
    (∀ (z γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)), ∀ᶠ M : ℝ in atTop,
      D * Real.exp (-(b - a) * (δ * M) / 4) ≤ (ω₀ z γ ε).val) ∧
    ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    let τ := D * Real.exp (-(b - a) * J / 4)
    ∀ {R σ : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    Real.exp (-a * J) / 100 ≤ σ / R →
    ∀ (c : E3) (ρ : ℝ), ρ ∈ Ioc (0 : ℝ) 1 → ξ * σ ≤ ρ → (∀ y ∈ B, c + ρ • y ∈ k) →
    let f := fun y : E3 => c + ρ • y
    ∀ {s : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {p q : Plane} {e : E3} {u : Plane → ℝ},
    dist q p + r + Δ ≤ s → ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
    (∀ z ∈ ball p s, ContDiffAt ℝ 2 u z) →
    (∀ z ∈ ball p s, ‖fderiv ℝ u z‖ ≤ 1) →
    (∀ z ∈ ball p s, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ L) →
    let P := i.toContinuousLinearMap.adjoint
    let h := fun x => ⟪e,x⟫ - u (P x)
    let S₀ := (fun z => i z + u z • e) '' ball p s
    let U := {x : E3 | P x ∈ ball p s ∧ |h x| < A}
    let V := U ∩ {y | 0 < h y}
    U ⊆ ball 0 (1/4) → f '' U ⊆ Ω → f '' S₀ ⊆ T →
    let S := (f ⁻¹' T) ∩ V
    (∀ x ∈ S, ∀ y ∈ S₀,
        dist (c + ρ • x) (c + ρ • y) ≤
          C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R → h x ≤ τ) ∧
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ →
      let a := i (P x)
      ∃ v v₀ : Plane → ℝ,
        let g := fun y => a + d • (i y + v y • e)
        tubeWallUnit T (f a) e (ρ * d) i v ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature T (f (g y)) ≤ C / ρ) ∧
        tubeWallUnit S a e d i v ∧ tubeWallUnit S₀ a e d i v₀ ∧ g 0 = x ∧
        (∀ y ∈ ball 0 1, d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) ∧
        ∀ (z γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
          τ ≤ (ω₀ z γ ε).val → tubeWallSmall (v - v₀) z.val γ.val ε.val := by
  obtain ⟨d,hd,C,hC,ω₀,hband⟩ :=
    tube_side_band hN hW he hs hG hk hsub L hr hA hΔ hab hδ
  refine ⟨d,hd,C,hC,ω₀,?_⟩
  intro T Ω hfin hT hp hstat hstable ξ D hξ hD C₀
  obtain ⟨hlim,hstep⟩ := hband hfin hξ hD C₀
  refine ⟨hlim,?_⟩
  filter_upwards [hstep] with M hM
  intro J τ R σ hR hlog hσ c ρ hρ hξσ hc f s i p q e u hrs hn hi hw hd' hm P h S₀ U V
    hu hΩ href S
  have hs' : 0 < s := by linarith only [hrs,hr,hΔ,dist_nonneg (x := q) (y := p)]
  obtain ⟨heq,hgraph,hw',_,_⟩ := tube_side_planar hA hn hi hw hd' hm
  have ho : IsOpen U := by
    have H := (tube_side_domain hn hi hs' hA hw').1
    rw [heq] at H
    exact H
  obtain ⟨hfull,hproper,hstation,hstab⟩ :=
    tube_side_dilation hT hp hstat hstable hρ.1 ho hΩ
  have hbase : S₀ ⊆ (f ⁻¹' T) ∩ U := by
    have hg : {z ∈ U | h z = 0} = S₀ := hgraph
    refine subset_inter (fun y hy => href (mem_image_of_mem f hy)) ?_
    rw [← hg]
    exact sep_subset _ _
  obtain ⟨h₀,hS,hpr,hst,hsb,hmiss⟩ :=
    tube_side_restrict hs' hA hn hi hw hd' hm hfull hproper hstation hstab hbase
  have heS : ((f ⁻¹' T) ∩ U) ∩ V = S := by
    rw [inter_assoc,inter_eq_self_of_subset_right (show V ⊆ U from inter_subset_left)]
  have hsub' : f '' S ⊆ T ∩ k := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hy.1,hc y (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1) (hu hy.2.1))⟩
  have hsides := hM hR hlog hσ c ρ hρ hξσ hc hrs hn hi hw hd' hm hu h₀
    (S := S) hsub' (by rw [← heS]; exact hS) (by rw [← heS]; exact hpr)
    (by rw [← heS]; exact hst) (by rw [← heS]; exact hsb) (by rw [← heS]; exact hmiss)
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hh : ContinuousAt h x :=
      (innerSL ℝ e).continuous.continuousAt.sub
        ((hw (P x) hx.1.1).continuousAt.comp P.continuous.continuousAt)
    exact inter_mem (ho.mem_nhds hx.1) (hh.eventually (isOpen_Ioi.mem_nhds hx.2))
  refine ⟨hsides.1,?_⟩
  intro x hx hpx hlow
  obtain ⟨v,v₀,hv',hv₀,hx',hh,hcurv,hconv⟩ := hsides.2 x hx hpx hlow
  obtain ⟨hgraph',hcurv'⟩ := tube_side_return (c := c) hT hv hρ.1 hv' hcurv
  exact ⟨v,v₀,hgraph',hcurv',hv',hv₀,hx',hh,hcurv,hconv⟩

end RemovableSingularityLean.OneSidedCurvature
