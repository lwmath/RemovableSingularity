/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth ambient tests in oriented coordinates

§2. The tangential gradient is the projection of
the ambient gradient. Pull back a localization weight by zero
extension across the edge of its coordinate disk.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open MeasureTheory
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {M S W : Set E3} {N : E3 → E3} {X : Plane → E3} {F : E3 → E3 → ℝ}
variable {A : E3 → E3 →L[ℝ] E3} {f : E3 → Fin 2 → E3}
variable {x : Plane} {y : E3} {u : E3 → ℝ}
variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "a" => svShape M N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)

theorem sv_smooth_grad (p : SVPatch M N) (hx : x ∈ ball 0 p.r) (hu : ContDiff ℝ 1 u) :
    svGrad p.X (u ∘ p.X) x = svProj (N (p.X x)) (gradient u (p.X x)) := by
  have h := ball_subset_closedBall hx
  have ht i := p.ht x h (b i)
  obtain ⟨_, hy, hd⟩ := jo_dual (p.hc x h) (p.hi x h) ht
  have hswap (i j) : ⟪D p.X x (b i), joDual p.X j x⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm]
    simpa only [eq_comm] using hd j i
  have hh := jo_dual_expand (p.hn x h) hy ht hswap (gradient u (p.X x))
  have hi (i) : ⟪D p.X x (b i), gradient u (p.X x)⟫ = D u (p.X x) (D p.X x (b i)) := by
    rw [real_inner_comm, inner_gradient_left]
  simp only [hi] at hh
  unfold svGrad
  rw [fderiv_comp _ (hu.differentiable one_ne_zero _) ((p.hc x h).differentiableAt (by decide))]
  exact hh

theorem sv_smooth_jet (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O) (hu : ContDiff ℝ 1 u) (hy : y ∈ M) :
    svJet M N u y = (u y, svProj (N y) (gradient u y)) := by
  obtain ⟨p, hp⟩ := hcov y hy
  obtain ⟨x, hx, rfl⟩ := (show y ∈ p.X '' ball 0 p.r by rw [← p.hiso]; exact ⟨hy,hp⟩)
  rw [sv_jet_chart p hx ((hu.differentiable one_ne_zero _).comp _
    ((p.hc _ (ball_subset_closedBall hx)).differentiableAt (by decide))), sv_smooth_grad p hx hu]

theorem sv_smooth_continuous (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hN : ContinuousOn N M) (hu : ContDiff ℝ 1 u) : ContinuousOn (svJet M N u) M := by
  have hg : Continuous (gradient u) :=
    (toDual ℝ E3).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)
  refine (hu.continuous.continuousOn.prodMk
    (hg.continuousOn.sub ((hN.inner (𝕜 := ℝ) hg.continuousOn).smul hN))).congr ?_
  exact fun _ hy => sv_smooth_jet hcov hu hy

theorem sv_pull_weight (p : SVPatch M N) {w : E3 → ℝ} (hw : ContDiff ℝ 1 w)
    (ht : tsupport w ⊆ p.O) :
    ∃ v : Plane → ℝ, (∀ x ∈ closedBall 0 p.r, ContDiffAt ℝ 1 v x) ∧ HasCompactSupport v ∧
      tsupport v ⊆ ball 0 p.r ∧ ∀ x ∈ ball 0 p.r, v x = w (p.X x) ∧
        svGrad p.X v x = svProj (N (p.X x)) (gradient w (p.X x)) := by
  classical
  let s := ball (0 : Plane) p.r
  let v := s.indicator (w ∘ p.X)
  have he (x) (hx : x ∈ s) : v =ᶠ[𝓝 x] w ∘ p.X :=
    (isOpen_ball.eventually_mem hx).mono fun _ hz => indicator_of_mem hz _
  have hsub : tsupport v ⊆ s := by
    intro x hx
    have hc : x ∈ closedBall 0 p.r := by
      refine closure_minimal ?_ isClosed_closedBall hx
      exact fun _ hz => ball_subset_closedBall (support_indicator_subset hz)
    have hmem : p.X x ∈ tsupport w := by
      by_contra hn
      apply (show x ∉ tsupport v from ?_) hx
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [(p.hc x hc).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hn)] with z hz
      by_cases h : z ∈ s
      · exact (indicator_of_mem h _).trans hz
      · exact indicator_of_notMem h _
    obtain ⟨z,hz,heq⟩ := (show p.X x ∈ p.X '' ball 0 p.r by
      rw [← p.hiso]; exact ⟨p.hmem x hc, ht hmem⟩)
    exact (sv_patch_inj p (ball_subset_closedBall hz) hc heq) ▸ hz
  refine ⟨v, ?_, (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (hsub.trans ball_subset_closedBall), hsub, ?_⟩
  · intro x hx
    by_cases h : x ∈ s
    · exact (hw.contDiffAt.comp _ ((p.hc x hx).of_le (by decide))).congr_of_eventuallyEq
        (he x h)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsub x) h))
  · intro x hx
    refine ⟨(he x hx).self_of_nhds, ?_⟩
    rw [← sv_smooth_grad p hx hw]
    simp only [svGrad, (he x hx).fderiv_eq]

end RemovableSingularityLean.LocalGeometry
