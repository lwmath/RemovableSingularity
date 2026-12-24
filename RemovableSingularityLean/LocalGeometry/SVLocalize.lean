/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVSmooth
public import RemovableSingularityLean.LocalGeometry.SVWeightedFlux
import RemovableSingularityLean.LocalGeometry.SVTransfer
import Mathlib.Tactic.Ring

/-!
# Localization with the partition derivative retained

§2. The difference of the two densities acts on a
localization weight via its first derivative. The coefficient is
an ambient covector and therefore agrees in overlapping charts.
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

/-- The Jacobi quadratic density for a value and a tangential gradient. -/
@[expose] noncomputable def svQuadratic (F : E3 → E3 → ℝ) (M : Set E3)
    (N : E3 → E3) (f : E3 → Fin 2 → E3) (z : E3 × (ℝ × E3)) : ℝ :=
  joP F (z.1,N z.1) z.2.2 z.2.2 - joQ F (z.1,N z.1) (f z.1)
    (fun i => svShape M N z.1 (f z.1 i)) * z.2.1 ^ 2

/-- Linear action of a partition derivative, including the square of the speed. -/
@[expose] noncomputable def svBoundary (F : E3 → E3 → ℝ) (M : Set E3)
    (N : E3 → E3) (f : E3 → Fin 2 → E3) (u : E3 → ℝ) (y : E3) : E3 →L[ℝ] ℝ :=
  let T := svShape M N y
  let H := ∑ i, ⟪f y i,T (f y i)⟫
  (u y ^ 2) • (svC F (y,N y) + (svB F (y,N y)).comp
    (H • ContinuousLinearMap.id ℝ E3 - T)).comp (svProj (N y))

local notation "Q₀" => (fun y => svQuadratic F M N f (y,svJet M N u y))
local notation "V₀" => (fun y => secondVariationDensity F Y y (N y))
local notation "C₀" => svBoundary F M N f u

private theorem sv_weight_identity (p : SVPatch M N) (hx : x ∈ ball 0 p.r)
    (hu : ContDiff ℝ 1 u) {w : E3 → ℝ} {v : Plane → ℝ}
    (hv : v x = w (p.X x) ∧ svGrad p.X v x = svProj (N (p.X x)) (gradient w (p.X x))) :
    joArea p.X x * (w (p.X x) * (Q₀ (p.X x) - V₀ (p.X x)) +
      C₀ (p.X x) (gradient w (p.X x))) =
    v x * (svForm F p.X (N ∘ p.X) (a ∘ p.X) (f ∘ p.X) (u ∘ p.X) x -
      joArea p.X x * V₀ (p.X x)) +
      joArea p.X x * (u ∘ p.X) x ^ 2 * svCorrection F (p.X x,N (p.X x))
        (a (p.X x)) (f (p.X x)) (svGrad p.X v x) := by
  have hj := sv_jet_chart p hx ((hu.differentiable one_ne_zero _).comp _
    ((p.hc _ (ball_subset_closedBall hx)).differentiableAt (by decide)))
  simp only [hj, hv.1, hv.2]
  change joArea p.X x * (w (p.X x) * (_ - _) + u (p.X x) ^ 2 *
    svCorrection F (p.X x,N (p.X x)) (a (p.X x)) (f (p.X x))
      (svProj (N (p.X x)) (gradient w (p.X x)))) = _
  simp only [svForm, svQuadratic, Function.comp_apply]
  ring

theorem sv_localize
    (hM : MeasurableSet M) (hreg : ∀ y ∈ M, ContDiffAt ℝ 3 (Function.uncurry F) (y,N y))
    (hh : ∀ x ∈ M, ∀ᶠ y in 𝓝 x, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hdata : ∀ y ∈ M, ‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
      joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0)
    (hu : ContDiff ℝ 1 u) (hY : ContDiff ℝ 1 Y)
    (he : ∀ y ∈ M, Y y = u y • N y)
    (p : SVPatch M N) (w : E3 → ℝ) (hw : ContDiff ℝ 1 w) (ht : tsupport w ⊆ p.O) :
    let R := fun y => w y * (Q₀ y - V₀ y) + C₀ y (gradient w y)
    IntegrableOn R M μ ∧ (∫ y in M, R y ∂μ) = 0 := by
  intro R
  obtain ⟨v,hv,hk,htv,hvw⟩ := sv_pull_weight p hw ht
  have hshape x hx := And.intro (fun i => sv_shape_chart p (x := x) hx (b i))
    (hdata _ (sv_patch_mem p hx).1).2
  have hgg x hx := hreg _ (p.hmem x hx)
  have hhh x hx := hh _ (sv_patch_mem p (x := x) hx).1
  have hc (x) (hx : x ∈ closedBall 0 p.r) : ContDiffAt ℝ 1 (u ∘ p.X) x :=
    hu.contDiffAt.comp _ ((p.hc x hx).of_le (by decide))
  have he' x hx := he _ (sv_patch_mem p (x := x) hx).1
  have hi := sv_weighted_integrable (A := a ∘ p.X) (f := f ∘ p.X) p.hc p.hi p.hN p.hn p.ht
    hgg hhh hshape hc v hv hk htv hY he'
  have hz := sv_weighted_integral (A := a ∘ p.X) (f := f ∘ p.X) p.hc p.hi p.hN p.hn p.ht
    hgg hhh hshape hc v hv hk htv hY he'
  have heq := fun x hx => sv_weight_identity (F := F) (Y := Y) (f := f) (w := w) p
    (x := x) hx hu (hvw x hx)
  refine sv_area_zero p hM ?_ (hi.congr_fun (fun x hx => (heq x hx).symm) measurableSet_ball) ?_
  · intro y _ hy
    have h : y ∉ tsupport w := mt (@ht y) hy
    simp [R, image_eq_zero_of_notMem_tsupport h, gradient, fderiv_of_notMem_tsupport ℝ h]
  · exact (setIntegral_congr_fun measurableSet_ball heq).trans hz

end RemovableSingularityLean.LocalGeometry
