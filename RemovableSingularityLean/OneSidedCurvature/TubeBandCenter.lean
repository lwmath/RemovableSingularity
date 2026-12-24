/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSidePhysical
public import RemovableSingularityLean.OneSidedCurvature.TubeTangentTube
public import RemovableSingularityLean.OneSidedCurvature.TubeNormalPatch
import RemovableSingularityLean.OneSidedCurvature.TubeTangentSlope
import RemovableSingularityLean.OneSidedCurvature.TubeTangentPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recenter the pair on either normal ray

§6. Allow a fixed fraction of the original radius. The two
profiles are parametrized at the same physical scale and the lower
profile is tangent at the center. On a smaller disk the vertical graphs
give a positive normal correspondence with vanishing chord distortion.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

local notation "s₀" => (1 / 2048 : ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem tube_band_center_pair (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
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
    ∀ {R : ℝ}, 0 < R → -Real.log R ≤ 3 * M / 2 →
    ∀ {σ : ℝ}, Real.exp (-a * J) / 100 ≤ σ / R →
    ∀ c ∈ T, ∀ {ρ : ℝ}, 0 < ρ → ξ * σ ≤ ρ → ρ ≤ cappedRadius T (R / 100) c →
    closedBall c ρ ⊆ Ω → (∀ y ∈ B, c + ρ • y ∈ k) →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t →
    (t ≤ ρ * τ ∨ t ≤ C₀ * Real.sqrt (Real.exp (-a * J) * Real.exp (-b * J)) * R) →
    c + t • e ∈ T →
    t ≤ ρ * τ ∧ τ ≤ 1 ∧
    ∃ (i : Plane →ₗᵢ[ℝ] E3) (v v₀ : Plane → ℝ),
      let g := fun y => c + (ρ * d) • (i y + v y • e)
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
      tubeWallUnit T c e (ρ * d) i v ∧ tubeWallUnit T c e (ρ * d) i v₀ ∧
      v₀ 0 = 0 ∧ fderiv ℝ v₀ 0 = 0 ∧ g 0 = c + t • e ∧
      (∀ y ∈ ball 0 1, d * (v y - v₀ y) ∈ Ioc (0 : ℝ) (C * τ)) ∧
      (∀ y ∈ ball 0 (1 / 2), gapBaseCurvature T (g y) ≤ C / ρ) ∧
      (∀ (z γ : Ioo (0:ℝ) 1) (ε : Ioi (0:ℝ)),
        τ ≤ (ω₀ z γ ε).val → tubeWallSmall (v - v₀) z.val γ.val ε.val) ∧
      ∀ ε : Ioi (0:ℝ), ε.val ≤ 1 / 4 →
        τ ≤ (ω₀ ⟨3 / 4,by constructor <;> norm_num⟩ ⟨1 / 2,by constructor <;> norm_num⟩ ε).val →
        tubeNormalPatch T c e (ρ * d) i v₀ v ε.val := by
  have hs₀ : 0 < s₀ := by norm_num
  have hr : 0 < s₀ / 2 := half_pos hs₀
  obtain ⟨d,hd,C,hC,ω₀,hband⟩ :=
    tube_side_band_physical hN hW he hs hG hk hsub 54 hr hs₀ hr hab hδ
  refine ⟨d,hd,C,hC,ω₀,?_⟩
  intro T Ω hfin hT hp hstat hstable ξ D hξ hD C₀
  obtain ⟨hlim,hstep⟩ := hband hfin hT hp hstat hstable hξ hD C₀
  refine ⟨hlim,?_⟩
  have hP := lt_add_one (4 * (3 / δ + 2 * a) / (b - a))
  filter_upwards [hstep,tube_band_area hab hδ hP hfin hξ hD hr
    (200 * |C₀| / ξ)] with M hM hsmall
  intro J τ R hR hlog σ hσ c hc ρ hpos hξσ hrad hΩ hchart e he' t ht ht' hmem
  have hR' : 0 < R / 100 := by positivity
  have hρ : ρ ∈ Ioc (0 : ℝ) 1 :=
    ⟨hpos,hrad.trans ((cappedRadius_le_reciprocal hc _).trans
      (div_le_self zero_le_one (le_add_of_nonneg_right (gapBaseCurvature_nonneg T c))))⟩
  obtain ⟨hn,i,u,hi,hu,hu',hw,hdu,h₂,hU,hU',href⟩ :=
    tube_tangent_tube hT hp hc hR' hρ hrad hΩ he'
  let P := i.toContinuousLinearMap.adjoint
  let x := (t / ρ) • e
  have hx : c + ρ • x = c + t • e := by
    unfold x
    rw [← mul_smul,mul_div_cancel₀ _ hρ.1.ne']
  have hPe : P e = 0 := by
    apply i.injective
    rw [white_projection_split hn hi,map_zero,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,sub_self]
  have hpx : P x = 0 := by unfold x; rw [map_smul,hPe,smul_zero]
  let h := fun z => ⟪e,z⟫ - u (P z)
  have hh : h x = t / ρ := by
    unfold h
    rw [hpx,hu,sub_zero,show x = (t / ρ) • e from rfl,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
  have hxpos : 0 < h x := by rw [hh]; exact div_pos ht hρ.1
  have hx0 : P x ∈ ball 0 s₀ := by rw [hpx]; exact mem_ball_self hs₀
  have hlow : h x ≤ τ := by
    rcases ht' with hnear | ht'
    · rw [hh]; exact (div_le_iff₀' hpos).mpr hnear
    apply le_trans _ hsmall.2.1
    refine tube_band_height (i := i) hn hw hdu hR hξ hσ
      hξσ (c := c) (x := x) (y := 0) hx0 ?_ ?_ ?_
    · rw [map_zero]; exact mem_ball_self hs₀
    · simp only [map_zero,hu,inner_zero_right,sub_zero]
    · rw [hx,smul_zero,add_zero,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,
        mul_one,Real.norm_of_nonneg ht.le]
      exact ht'
  have hinside : |h x| < s₀ := by
    rw [abs_of_pos hxpos]
    exact (hlow.trans hsmall.1.2).trans_lt (half_lt_self hs₀)
  obtain ⟨_,hgraph⟩ := hM hR hlog hσ c ρ hρ hξσ hchart
    (s := s₀) (i := i) (p := 0) (q := 0) (by norm_num)
    hn hi hw hdu h₂ hU hU' href
  have hpx' : P x ∈ closedBall 0 (s₀ / 2) := by
    rw [hpx]; exact mem_closedBall_self hr.le
  obtain ⟨v,v₀,hv,hcurv,_,hv₀,hcenter,hgap,_,hconv⟩ :=
    hgraph x ⟨show c + ρ • x ∈ T by rwa [hx],⟨hx0,hinside⟩,hxpos⟩ hpx' hlow
  change i (P x) + d • (i 0 + v 0 • e) = x at hcenter
  have hq : i (i.toContinuousLinearMap.adjoint x) = 0 := by rw [hpx,map_zero]
  rw [show i (P x) = 0 from hq,zero_add] at hcenter
  rw [hq] at hv hv₀ hcurv
  simp only [smul_zero,add_zero] at hv
  obtain ⟨hbase,hzero,hdzero⟩ := tube_tangent_pair hT hd.1 hρ.1 hn hi hu
    hu' href hv₀
  have htτ : t ≤ ρ * τ := (div_le_iff₀' hρ.1).mp (hh ▸ hlow)
  have hτ : τ ≤ 1 := hsmall.1.2.trans (by norm_num)
  refine ⟨htτ,hτ,i,v,v₀,hn,hi,hv,hbase,hzero,hdzero,?_,?_,?_,hconv,?_⟩
  · change c + (ρ * d) • (i 0 + v 0 • e) = c + t • e
    rw [mul_smul,hcenter,hx]
  · intro y hy
    rw [(hgap y hy).1]
    exact (hgap y hy).2
  · intro y hy
    simpa only [zero_add,mul_smul] using hcurv y hy
  · intro ε hε htol
    obtain ⟨hgrad,hLip⟩ := tube_tangent_slope hd hn hi hu' hw h₂ hv₀
    refine tube_normal_patch (mul_pos hρ.1 hd.1) ⟨ε.property,hε⟩ hn hi hbase hv hgrad hLip
      (hconv ⟨3 / 4,by constructor <;> norm_num⟩ ⟨1 / 2,by constructor <;> norm_num⟩ ε htol) ?_
    intro z hz
    have H := (hgap z hz).2.1
    rw [← (hgap z hz).1] at H
    exact pos_of_mul_pos_right H hd.1.le

end RemovableSingularityLean.OneSidedCurvature
