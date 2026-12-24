/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeAff
public import RemovableSingularityLean.LocalGeometry.SVShape
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

/-!
# Affine functional in the stability coordinates

§4. Express the projected normal equation in the
same signed shape and tangential derivative used in the stability
form. The functional is linear in the value and gradient of the test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

/-- Component of the projected signed normal. -/
@[expose] noncomputable def tubeComponent (e t : E3) (w : E3 → ℝ) (N : E3 → E3) (y : E3) :=
  ⟪t,svProj (leafNormal (graphHeight e w) y) (N y)⟫

/-- Left side of the weak equation evaluated at a test value and gradient. -/
@[expose] noncomputable def tubeAffTest (F : E3 → E3 → ℝ) (e t : E3) (w : E3 → ℝ)
    (M : Set E3) (N : E3 → E3) (f : E3 → Fin 2 → E3) (y : E3) : Jet →L[ℝ] ℝ :=
  let n := N y
  let A := svShape M N y
  let R := tubeAffFields F e t w y n A
  let q := joQ F (y,n) (f y) (fun i => A (f y i))
  let v := svJet M N (tubeComponent e t w N) y
  (joP F (y,n) v.2 - R.1).comp (ContinuousLinearMap.snd ℝ ℝ E3) +
    (R.2 - q * v.1) • ContinuousLinearMap.fst ℝ ℝ E3

theorem tube_aff_test_apply (F : E3 → E3 → ℝ) (e t : E3) (w : E3 → ℝ)
    (M : Set E3) (N : E3 → E3) (f : E3 → Fin 2 → E3) (y : E3) (u : Jet) :
    let n := N y
    let A := svShape M N y
    let R := tubeAffFields F e t w y n A
    let q := joQ F (y,n) (f y) (fun i => A (f y i))
    let v := svJet M N (tubeComponent e t w N) y
    tubeAffTest F e t w M N f y u =
      joP F (y,n) v.2 u.2 - q * v.1 * u.1 - R.1 u.2 + R.2 * u.1 := by
  intro n A R q v
  change joP F (y,n) v.2 u.2 - R.1 u.2 + (R.2 - q * v.1) * u.1 = _
  ring

theorem tube_aff_surface_shape {d : E3 → ℝ}
    (p : SVPatch M N) {x : Plane} (hx : x ∈ Disk p.r)
    (hd : ∀ y ∈ Cl p.r, defines_surface_at 2 d S (p.X y) ∧ leafNormal d (p.X y) = N (p.X y)) :
    svShape M N (p.X x) = (D (leafNormal d) (p.X x)).comp (svProj (leafNormal d (p.X x))) := by
  let n := leafNormal d ∘ p.X
  let A := (D (leafNormal d) (p.X x)).comp (svProj (n x))
  have h := ball_subset_closedBall hx
  have hn : n =ᶠ[𝓝 x] N ∘ p.X :=
    (isOpen_ball.eventually_mem hx).mono fun y hy => (hd y (ball_subset_closedBall hy)).2
  have hnx : n x = N (p.X x) := hn.self_of_nhds
  have hdiff : DifferentiableAt ℝ (leafNormal d) (p.X x) :=
    (gap_local_normal_eventually (hd x h).1).self_of_nhds.1.differentiableAt one_ne_zero
  have hA : svShape M N (p.X x) = A := by
    refine sv_shape_eq p hx ?_ ?_
    · intro i
      rw [← hn.fderiv_eq]
      unfold n
      rw [fderiv_comp _ hdiff ((p.hc x h).differentiableAt (by decide))]
      change D (leafNormal d) (p.X x) (D p.X x (b i) - ⟪n x,D p.X x (b i)⟫ • n x) = _
      rw [hnx,p.ht x h,zero_smul,sub_zero]
      rfl
    change D (leafNormal d) (p.X x) (N (p.X x) - ⟪n x,N (p.X x)⟫ • n x) = 0
    rw [hnx,real_inner_self_eq_norm_sq,p.hn x h,one_pow,one_smul,sub_self,map_zero]
  exact hA

theorem tube_aff_test_chart {d w : E3 → ℝ} {e t : E3}
    (p : SVPatch M N) {x : Plane} (hx : x ∈ Disk p.r)
    (hd : ∀ y ∈ Cl p.r, defines_surface_at 2 d S (p.X y) ∧ leafNormal d (p.X y) = N (p.X y))
    (hv : ContDiffAt ℝ 1 (tubeComponent e t w N ∘ p.X) x)
    (F : E3 → E3 → ℝ) (f : E3 → Fin 2 → E3) (u : Jet) :
    let n := leafNormal d ∘ p.X
    let A := (D (leafNormal d) (p.X x)).comp (svProj (n x))
    let v := tubeComponent e t w (leafNormal d) ∘ p.X
    let R := tubeAffFields F e t w (p.X x) (n x) A
    tubeAffTest F e t w M N f (p.X x) u =
      joP F (p.X x,n x) (svGrad p.X v x) u.2 -
        joQ F (p.X x,n x) (f (p.X x)) (fun i => A (f (p.X x) i)) * v x * u.1 -
        R.1 u.2 + R.2 * u.1 := by
  intro n A v R
  have hn : n =ᶠ[𝓝 x] N ∘ p.X :=
    (isOpen_ball.eventually_mem hx).mono fun y hy => (hd y (ball_subset_closedBall hy)).2
  have hnx : n x = N (p.X x) := hn.self_of_nhds
  have hA : svShape M N (p.X x) = A := tube_aff_surface_shape p hx hd
  have hw : tubeComponent e t w N ∘ p.X =ᶠ[𝓝 x] v :=
    hn.symm.mono fun y hy => congrArg (fun z =>
      ⟪t,svProj (leafNormal (graphHeight e w) (p.X y)) z⟫) hy
  have hjet : svJet M N (tubeComponent e t w N) (p.X x) = (v x,svGrad p.X v x) := by
    rw [sv_jet_chart p hx (hv.differentiableAt one_ne_zero)]
    exact Prod.ext hw.self_of_nhds (by simp only [svGrad,hw.fderiv_eq])
  rw [tube_aff_test_apply]
  rw [hjet,hA,← hnx]

end RemovableSingularityLean.OneSidedCurvature
