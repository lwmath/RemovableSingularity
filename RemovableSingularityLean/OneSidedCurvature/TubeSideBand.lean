/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSideScaled
public import RemovableSingularityLean.OneSidedCurvature.TubeBandArea
public import RemovableSingularityLean.OneSidedCurvature.TubeBandHeight

/-!
# Uniform vertical graphs for neighboring sheets on the band

§6. Take one exponent above the area
threshold. Fix the normalized graph radius and curvature bound before
the surface, band parameter, center, physical scale and reference disk.
Use the finite area of the original set and containment of the dilated
sheet. Normal projection of these vertical graphs is a separate step.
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

theorem tube_side_band (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    (L : ℝ)
    {r A Δ : ℝ} (hr : 0 < r) (hA : 0 < A) (hΔ : 0 < Δ)
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∃ ω₀ : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 → Ioi (0:ℝ) → Ioi (0:ℝ),
    ∀ {T : Set E3}, μ T < ⊤ → ∀ {ξ D : ℝ}, 0 < ξ → 0 < D → ∀ C₀ : ℝ,
    (∀ (z γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)), ∀ᶠ M : ℝ in atTop,
      D * Real.exp (-(b - a) * (δ * M) / 4) ≤ (ω₀ z γ ε).val) ∧
    ∀ᶠ M : ℝ in atTop,
    let J := δ * M
    let τ := D * Real.exp (-(b - a) * J / 4)
    ∀ {R σ : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    Real.exp (-a * J) / 100 ≤ σ / R →
    ∀ (c : E3) (ρ : ℝ), ρ ∈ Ioc (0 : ℝ) 1 → ξ * σ ≤ ρ → (∀ y ∈ B, c + ρ • y ∈ k) →
    let F := fun y n => chartScale (chartIntegrand φ G) c ρ (y, n)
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
    U ⊆ ball 0 (1/4) → stationary F S₀ U →
    ∀ {S : Set E3}, (fun y : E3 => c + ρ • y) '' S ⊆ T →
      embedded_surface S → proper_in S V → stationary F S V → stable F S V →
      (∀ R ∈ Ioo (0 : ℝ) s, ∀ x ∈ closure S, P x ∈ closedBall p R → h x ≠ 0) →
      (∀ x ∈ S, ∀ y ∈ S₀,
        dist (c + ρ • x) (c + ρ • y) ≤
          C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R → h x ≤ τ) ∧
      ∀ x ∈ S, P x ∈ closedBall q r → h x ≤ τ →
      let a := i (P x)
      ∃ v v₀ : Plane → ℝ,
        let g := fun y => a + d • (i y + v y • e)
        tubeWallUnit S a e d i v ∧ tubeWallUnit S₀ a e d i v₀ ∧ g 0 = x ∧
        (∀ y ∈ ball 0 1, d * (v y - v₀ y) = h (g y) ∧ h (g y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
        (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature S (g y) ≤ C) ∧
        ∀ (z γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
          τ ≤ (ω₀ z γ ε).val → tubeWallSmall (v - v₀) z.val γ.val ε.val := by
  obtain ⟨P,hP⟩ := exists_gt (max (0 : ℝ) (4 * (3 / δ + 2 * a) / (b - a)))
  obtain ⟨hP₀,hP'⟩ := max_lt_iff.mp hP
  obtain ⟨t,ht,d,hd,C,hC,modulus,hwall⟩ :=
    tube_side_disk_scaled hN hW he hs hG hk hsub L hP₀ hr hA hΔ
  refine ⟨d,hd,C,hC,modulus,?_⟩
  intro T hfin ξ D hξ hD C₀
  constructor
  · intro z γ ε
    filter_upwards [tube_band_area hab hδ hP' hfin hξ hD (modulus z γ ε).2 C₀] with M harea
    exact harea.1.2
  filter_upwards [tube_band_area hab hδ hP' hfin hξ hD ht.1 (200 * |C₀| / ξ)] with M harea
  intro J τ
  obtain ⟨hτ,hsep,hmass⟩ := harea
  intro R σ hR hlog hσ c ρ hρ hξσ hc F s i p q e u hrs hn hi hw hd' hm P' h S₀ U V
    hu href S hsub' hS hp hstat hstable hmiss
  constructor
  · intro x hx y hy hxy
    have hg : {z ∈ U | h z = 0} = S₀ := (tube_side_planar hA hn hi hw hd' hm).2.1
    have hy' : y ∈ {z ∈ U | h z = 0} := hg.symm ▸ hy
    exact (tube_band_height (i := i) hn hw hd' hR hξ hσ hξσ
      (hp.1 hx).1.1 hy'.1.1 hy'.2 hxy).trans hsep
  intro x hx hxq hlow
  have hμ := hmass hR hlog hσ hξσ hsub'
  exact hwall c ρ ⟨hρ.1.le,hρ.2⟩ hc hrs hn hi hw hd' hm hu href hS hp hstat hstable hmiss
    hτ hμ x hx hxq hlow

end RemovableSingularityLean.OneSidedCurvature
