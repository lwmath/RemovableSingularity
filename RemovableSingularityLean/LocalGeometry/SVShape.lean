/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVJet
public import RemovableSingularityLean.LocalGeometry.JOPatch
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A common shape operator on overlapping charts

§2. Project before applying the relative normal
derivative. Only its restriction to tangent vectors is needed, and
that restriction is fixed by the chain rule in any chart.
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

/-- The projection onto the tangent plane for a unit normal. -/
@[expose] noncomputable def svProj (n : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (innerSL ℝ n).smulRight n

/-- Derivative of the normal, extended by zero on the normal line. -/
@[expose] noncomputable def svShape (M : Set E3) (N : E3 → E3) (y : E3) : E3 →L[ℝ] E3 :=
  (fderivWithin ℝ N M y).comp (svProj (N y))

theorem sv_shape_chart (p : SVPatch M N) (hx : x ∈ ball 0 p.r) (v : Plane) :
    svShape M N (p.X x) (D p.X x v) = D (N ∘ p.X) x v := by
  have h := ball_subset_closedBall hx
  have hcov : p.X '' ball 0 p.r ∈ 𝓝[M] (p.X x) := by
    rw [← p.hiso]
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (p.ho.mem_nhds (sv_patch_mem p hx).2))
  have hd : DifferentiableWithinAt ℝ N M (p.X x) := by
    have hu : DifferentiableAt ℝ (N ∘ p.X) (p.Q (p.X x)) := by
      rw [p.hinv x h]
      exact (p.hN x h).differentiableAt one_ne_zero
    refine (hu.comp _ (p.hQ.differentiable one_ne_zero _)).differentiableWithinAt
      |>.congr_of_eventuallyEq_of_mem ?_ (sv_patch_mem p hx).1
    filter_upwards [hcov] with z hz
    obtain ⟨t, ht, rfl⟩ := hz
    simp only [Function.comp_apply, p.hinv t (ball_subset_closedBall ht)]
  have he := hd.hasFDerivWithinAt.comp_hasFDerivAt x
    ((p.hc x h).differentiableAt (by decide)).hasFDerivAt
    ((isOpen_ball.eventually_mem hx).mono fun _ hz => (sv_patch_mem p hz).1)
  rw [he.fderiv]
  change fderivWithin ℝ N M (p.X x) (D p.X x v - ⟪N (p.X x), D p.X x v⟫ • N (p.X x)) = _
  rw [p.ht x h, zero_smul, sub_zero]
  rfl

theorem sv_shape_eq (p : SVPatch M N) (hx : x ∈ ball 0 p.r) {T : E3 →L[ℝ] E3}
    (hd : ∀ i, T (D p.X x (b i)) = D (N ∘ p.X) x (b i)) (hz : T (N (p.X x)) = 0) :
    svShape M N (p.X x) = T := by
  have h := ball_subset_closedBall hx
  have ht i := p.ht x h (b i)
  obtain ⟨_, hy, hdY⟩ := jo_dual (p.hc x h) (p.hi x h) ht
  have hzero : svShape M N (p.X x) (N (p.X x)) = 0 := by
    change fderivWithin ℝ N M (p.X x) (N (p.X x) - ⟪N (p.X x),N (p.X x)⟫ • N (p.X x)) = 0
    simp [p.hn x h]
  apply ContinuousLinearMap.ext
  intro v
  have hv := jo_dual_expand (p.hn x h) ht hy hdY v
  have he := (sub_eq_iff_eq_add.mp hv.symm)
  rw [he]
  simp only [map_add, map_sum, map_smul, hz, hzero, hd, sv_shape_chart p hx]

variable {l L : ℝ} {Y : E3 → E3}
local notation "Ω" => ball (0 : E3) 1
local notation "μ" => surfaceMeasure E3
local notation "a" => svShape M N
local notation "q" => (fun y => joQ F (y,N y) (f y) (fun i => a y (f y i)))
local notation "σ" => (fun y => ∑ i, ‖a y (f y i)‖ ^ 2)

theorem sv_surface_fields
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hg : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : stationary F S (Ω \ {0}))
    (hm : M ⊆ S ∩ Ω) (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O) :
    ∃ f : E3 → Fin 2 → E3, ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0 := by
  classical
  have h (y) : ∃ t : Fin 2 → E3, y ∈ M → ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ t ∧ (∀ i, ⟪N y,t i⟫ = 0) ∧
      joCurvature F (y,N y) t (fun i => a y (t i)) = 0 := by
    by_cases hy : y ∈ M
    · obtain ⟨p, hp⟩ := hcov y hy
      obtain ⟨x, hx, rfl⟩ := (show y ∈ p.X '' ball 0 p.r by rw [← p.hiso]; exact ⟨hy,hp⟩)
      obtain ⟨T, t, ht⟩ := jo_patch_fields (N := N ∘ p.X) hl hb hh hg hs hstat
        (fun z hz => (hm (p.hmem z hz)).2) (fun _ hz => (hm (sv_patch_mem p hz).1).1)
        p.hc p.hi p.hN p.hn p.ht
      obtain ⟨hT, hA, hz, hf, he, hS⟩ := ht x hx
      refine ⟨t x, fun _ => ?_⟩
      rw [sv_shape_eq p hx hT hz]
      exact ⟨p.hn _ (ball_subset_closedBall hx), hA, hz, hf, he, hS⟩
    · exact ⟨0, fun h' => (hy h').elim⟩
  choose t ht using h
  exact ⟨t, ht⟩

end RemovableSingularityLean.LocalGeometry
