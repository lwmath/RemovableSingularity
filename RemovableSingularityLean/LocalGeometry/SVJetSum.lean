/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVJet
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Additivity of the surface jet for compact decompositions

§2. Differentiate on a common set of full area, using
Rademacher's theorem in each patch before adding the jets.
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

theorem sv_jet_sum {ι : Type*} [Fintype ι] {η : ι → E3 → ℝ}
    (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hη : ∀ j, ∃ B, LipschitzOnWith B (η j) M)
    (hs : ∀ y ∈ M, ∑ j, η j y = u y) :
    ∀ᵐ y ∂(surfaceMeasure E3).restrict M, svJet M N u y = ∑ j, svJet M N (η j) y := by
  apply ae_restrict_of_open_cover (O := fun p : SVPatch M N => p.O) (fun p => p.ho)
    (fun y hy => mem_iUnion.mpr (hcov y hy))
  intro p
  let s := ball (0 : Plane) p.r
  have hc : ContDiffOn ℝ 2 p.X (closedBall 0 p.r) := fun x hx => (p.hc x hx).contDiffWithinAt
  have hsub : s ⊆ closedBall 0 p.r := ball_subset_closedBall
  obtain ⟨L, hL⟩ := hc.exists_lipschitzOnWith (by decide)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hX : MapsTo p.X s M := fun _ hx => (sv_patch_mem p hx).1
  rw [p.hiso]
  apply (ae_gap_image_iff isOpen_ball ((sv_patch_inj p).mono hsub)
    (hc.mono hsub) (fun x hx => p.hi x (hsub hx)) _).mpr
  have hd (j) : ∀ᵐ x ∂(gapParamArea p.X).restrict s, DifferentiableAt ℝ (η j ∘ p.X) x := by
    obtain ⟨_, hj⟩ := hη j
    have hh := ((hj.comp (hL.mono hsub) hX).ae_differentiableWithinAt_of_mem
      (μ := volume)).filter_mono (gapParamArea_ac p.X s).ae_le
    filter_upwards [hh, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxs
    exact (hx hxs).differentiableAt (isOpen_ball.mem_nhds hxs)
  filter_upwards [ae_all_iff.mpr hd, ae_restrict_mem isOpen_ball.measurableSet] with x hdx hx
  have heq : u ∘ p.X =ᶠ[𝓝 x] fun y => ∑ j, (η j ∘ p.X) y :=
    (isOpen_ball.eventually_mem hx).mono fun _ hy => (hs _ (hX hy)).symm
  have hd' : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (η j ∘ p.X) x := fun j _ => hdx j
  have hu : DifferentiableAt ℝ (u ∘ p.X) x :=
    (DifferentiableAt.fun_sum hd').congr_of_eventuallyEq heq
  simp_rw [sv_jet_chart p hx hu, fun j => sv_jet_chart p hx (hdx j)]
  refine Prod.ext (by simp only [Prod.fst_sum, hs _ (hX hx)]) ?_
  simp only [Prod.snd_sum, svGrad, heq.fderiv_eq, fderiv_fun_sum hd', sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

end RemovableSingularityLean.LocalGeometry
