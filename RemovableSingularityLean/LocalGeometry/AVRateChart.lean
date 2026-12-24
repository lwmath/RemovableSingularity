/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.AVTransport
public import RemovableSingularityLean.LocalGeometry.AVGradient
import RemovableSingularityLean.LocalGeometry.AVHorizontal
import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Time derivative at each starting plane

§2. The ordinary chain rule for the chart cofactor gives
the horizontal differential and the anisotropic contraction. The
positive initial volume weight cancels.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Bundle
open scoped Bundle Manifold
local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {e : OpenPartialHomeomorph N E3}
  {X : (x : N) → TangentSpace I₃ x} {Φ : ℝ → N → N} {ε : ℝ}
open RemovalCriteria
local notation "End₃" => E3 →L[ℝ] E3
local notation "J" => (E3 × E3) × (E3 × (E3 →L[ℝ] E3))
local notation "T" => TangentBundle I₃ N

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
theorem av_coord_ne
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (p : AVUnit N) (hp : p.val.1 ∈ e.source) : avCoord e p ≠ 0 := by
  obtain ⟨⟨x,n⟩,hn⟩ := p
  change x ∈ e.source at hp
  obtain ⟨y,hy,rfl⟩ := e.symm.surjOn hp
  intro h
  have hh := av_coord_apply he hs hy n hn
  rw [h,map_zero] at hh
  exact one_ne_zero (hn.symm.trans ((congrArg norm hh.symm).trans norm_zero))

private theorem av_rate_at
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    {Y : E3 → E3} {Ψ : ℝ → E3 → E3}
    (hY : ContDiff ℝ 1 Y) (hΨ : Ψ 0 = id)
    {y z : E3} (hy : y ∈ e.target) (hz : z ≠ 0)
    (h : ∀ᶠ z in 𝓝 y, X (e.symm z) = chartLift e z (Y z))
    (h₁ : HasDerivAt (fun t => Ψ t y) (Y y) 0)
    (h₂ : HasDerivAt (fun t => fderiv ℝ (Ψ t) y) (fderiv ℝ Y y) 0) :
    HasDerivAt (fun t => avChartValue e G ((y,z),Ψ t y,fderiv ℝ (Ψ t) y))
      (avRate G X (e.symm y) (chartNormal e y z)) 0 := by
  let q := fun t => (Ψ t y,cofactorNormal (fderiv ℝ (Ψ t) y) z)
  have hi : fderiv ℝ (Ψ 0) y = ContinuousLinearMap.id ℝ E3 := by rw [hΨ,fderiv_id]
  have hq := h₁.prodMk (hasDerivAt_cofactorNormal hi h₂ z)
  have hq₀ : q 0 = (y,z) := by simp only [q,cofactorNormal_id,hΨ,id_eq,fderiv_id]
  have hg : DifferentiableAt ℝ (chartIntegrand e G) (q 0) := by
    rw [hq₀]
    exact (contDiffAt_chartIntegrand he hs hG hy hz).differentiableAt (by decide)
  have hd := (hg.hasFDerivAt.comp_hasDerivAt (f := q) 0 hq).div_const (chartWeight e y)
  have ha := av_gradient_chart he hs hX hy (hY.differentiable one_ne_zero y) h
  rw [hq₀,av_horizontal he hs hG hy hz _ _ (avGradient X (e.symm y)) ha,
    mul_div_cancel_left₀ _ (chartWeight_pos he hs hy).ne'] at hd
  unfold avRate
  rw [h.self_of_nhds]
  exact hd

theorem av_rate_chart
    (he : ContMDiffOn I₃ I₃ ∞ e e.source) (hs : ContMDiffOn I₃ I₃ ∞ e.symm e.target)
    (hG : elliptic_integrand G)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    {Y : E3 → E3} {Ψ : ℝ → E3 → E3}
    (hY : ContDiff ℝ 1 Y) (hΨ : Ψ 0 = id)
    (p : AVUnit N) (hp : p.val.1 ∈ e.source)
    (h : ∀ᶠ z in 𝓝 (e p.val.1), X (e.symm z) = chartLift e z (Y z))
    (h₁ : HasDerivAt (fun t => Ψ t (e p.val.1)) (Y (e p.val.1)) 0)
    (h₂ : HasDerivAt (fun t => fderiv ℝ (Ψ t) (e p.val.1)) (fderiv ℝ Y (e p.val.1)) 0) :
    HasDerivAt (fun t => avChartValue e G ((e p.val.1,avCoord e p),
      Ψ t (e p.val.1),fderiv ℝ (Ψ t) (e p.val.1))) (avRate G X p.val.1 p.val.2) 0 := by
  have ht := av_rate_at he hs hG hX hY hΨ (e.map_source hp) (av_coord_ne he hs p hp) h h₁ h₂
  suffices hh : avRate G X (e.symm (e p.val.1)) (chartNormal e (e p.val.1) (avCoord e p)) =
      avRate G X p.val.1 p.val.2 by
    rw [hh] at ht
    exact ht
  obtain ⟨⟨x,n⟩,hn⟩ := p
  change x ∈ e.source at hp
  obtain ⟨y,hy,rfl⟩ := e.symm.surjOn hp
  change avRate G X (e.symm (e (e.symm y))) (chartNormal e (e (e.symm y))
    (avCoord e ⟨⟨e.symm y,n⟩,hn⟩)) = avRate G X (e.symm y) n
  rw [e.right_inv hy,av_coord_apply he hs hy n hn]

end RemovableSingularityLean.LocalGeometry
