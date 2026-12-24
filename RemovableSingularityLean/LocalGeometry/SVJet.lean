/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Identifying the differential of a surface test

§2. Although the ambient representative of a relative
derivative can be nonunique, its tangential projection equals the
gradient in the reciprocal chart frame.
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

theorem sv_jet_zero (h : ∀ᶠ z in 𝓝[M] y, u z = 0) (hy : y ∈ M) : svJet M N u y = 0 := by
  have he : u =ᶠ[𝓝[M] y] fun _ => 0 := h
  have hz : u y = 0 := he.self_of_nhdsWithin hy
  simp [svJet, gapTangentialGradient, gradientWithin, he.fderivWithin_eq_of_mem hy, hz]

theorem sv_jet_chart (p : SVPatch M N) (hx : x ∈ ball 0 p.r)
    (hd : DifferentiableAt ℝ (u ∘ p.X) x) :
    svJet M N u (p.X x) = (u (p.X x), svGrad p.X (u ∘ p.X) x) := by
  have h := ball_subset_closedBall hx
  have hcov : p.X '' ball 0 p.r ∈ 𝓝[M] (p.X x) := by
    rw [← p.hiso]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (p.ho.mem_nhds (sv_patch_mem p hx).2))
  have hd' : DifferentiableWithinAt ℝ u M (p.X x) := by
    have hu : DifferentiableAt ℝ (u ∘ p.X) (p.Q (p.X x)) := by rwa [p.hinv x h]
    refine (hu.comp _ (p.hQ.differentiable one_ne_zero _)).differentiableWithinAt
      |>.congr_of_eventuallyEq_of_mem ?_ (sv_patch_mem p hx).1
    filter_upwards [hcov] with z hz
    obtain ⟨a, ha, rfl⟩ := hz
    simp only [Function.comp_apply, p.hinv a (ball_subset_closedBall ha)]
  have he := hd'.hasFDerivWithinAt.comp_hasFDerivAt x
    ((p.hc x h).differentiableAt (by decide)).hasFDerivAt
    ((isOpen_ball.eventually_mem hx).mono fun _ hz => (sv_patch_mem p hz).1)
  have ht i := p.ht x h (b i)
  obtain ⟨_, hy, hdY⟩ := jo_dual (p.hc x h) (p.hi x h) ht
  have hswap (i j) : ⟪D p.X x (b i), joDual p.X j x⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm]
    simpa only [eq_comm] using hdY j i
  have hh := jo_dual_expand (p.hn x h) hy ht hswap (gradientWithin u M (p.X x))
  have hi (i) : ⟪D p.X x (b i), gradientWithin u M (p.X x)⟫ =
      fderivWithin ℝ u M (p.X x) (D p.X x (b i)) := by
    rw [real_inner_comm, inner_gradientWithin_left]
  simp only [hi] at hh
  refine Prod.ext ?_ ?_
  · rfl
  change gapTangentialGradient M (N (p.X x)) u (p.X x) = svGrad p.X (u ∘ p.X) x
  unfold svGrad
  rw [he.fderiv]
  exact hh.symm

end RemovableSingularityLean.LocalGeometry
