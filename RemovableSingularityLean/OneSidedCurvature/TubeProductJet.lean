/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVJet
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapBaseArea
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Product rule for the surface jet

§4. Restrict each locally Lipschitz factor to the compact
image of a closed chart disk. Rademacher's theorem gives a common
set of full area on which both products can be differentiated in
the chart. The relative derivatives enter only after projection.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M : Set E3} {N : E3 → E3} {u v : E3 → ℝ}

private theorem tube_jet_mul_at (p : SVPatch M N) {x : Plane} (hx : x ∈ ball 0 p.r)
    (hu : DifferentiableAt ℝ (u ∘ p.X) x) (hv : DifferentiableAt ℝ (v ∘ p.X) x) :
    (svJet M N (u * v) (p.X x)).2 =
      u (p.X x) • (svJet M N v (p.X x)).2 + v (p.X x) • (svJet M N u (p.X x)).2 := by
  have hd : DifferentiableAt ℝ ((u * v) ∘ p.X) x := hu.mul hv
  rw [sv_jet_chart p hx hd, sv_jet_chart p hx hv, sv_jet_chart p hx hu]
  have he : (u * v) ∘ p.X = (u ∘ p.X) * (v ∘ p.X) := rfl
  simp only [svGrad, he, fderiv_mul hu hv, add_apply, smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Function.comp_apply]

/-- Product and squared-cutoff product rules hold on a common set
of full surface area for two locally Lipschitz factors. -/
theorem tube_product_jets (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hu : LocallyLipschitzOn M u) (hv : LocallyLipschitzOn M v) :
    ∀ᵐ y ∂(surfaceMeasure E3).restrict M,
      (svJet M N (u * v) y).2 =
        u y • (svJet M N v y).2 + v y • (svJet M N u y).2 ∧
      (svJet M N (u ^ 2 * v) y).2 =
        u y ^ 2 • (svJet M N v y).2 + (2 * u y * v y) • (svJet M N u y).2 := by
  apply ae_restrict_of_open_cover (O := fun p : SVPatch M N => p.O) (fun p => p.ho)
    (fun y hy => mem_iUnion.mpr (hcov y hy))
  intro p
  let s := ball (0 : Plane) p.r
  let K := closedBall (0 : Plane) p.r
  have hc : ContDiffOn ℝ 2 p.X K := fun x hx => (p.hc x hx).contDiffWithinAt
  have hsub : s ⊆ K := ball_subset_closedBall
  obtain ⟨_,hL⟩ := hc.exists_lipschitzOnWith (by decide)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hk : IsCompact (p.X '' K) :=
    (isCompact_closedBall _ _).image_of_continuousOn hc.continuousOn
  have hm : p.X '' K ⊆ M := image_subset_iff.mpr fun x hx => p.hmem x hx
  have hX : MapsTo p.X s (p.X '' K) := fun _ hx => mem_image_of_mem _ (hsub hx)
  rw [p.hiso]
  apply (ae_gap_image_iff isOpen_ball ((sv_patch_inj p).mono hsub)
    (hc.mono hsub) (fun x hx => p.hi x (hsub hx)) _).mpr
  have hd {w : E3 → ℝ} (hw : LocallyLipschitzOn M w) :
      ∀ᵐ x ∂(gapParamArea p.X).restrict s, DifferentiableAt ℝ (w ∘ p.X) x := by
    obtain ⟨_,hw'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk (hw.mono hm)
    have h := ((hw'.comp (hL.mono hsub) hX).ae_differentiableWithinAt_of_mem
      (μ := volume)).filter_mono (gapParamArea_ac p.X s).ae_le
    filter_upwards [h, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxs
    exact (hx hxs).differentiableAt (isOpen_ball.mem_nhds hxs)
  filter_upwards [hd hu,hd hv,ae_restrict_mem isOpen_ball.measurableSet] with x h₁ h₂ hx
  refine ⟨tube_jet_mul_at p hx h₁ h₂,?_⟩
  have hsq : DifferentiableAt ℝ ((u * u) ∘ p.X) x := h₁.mul h₁
  rw [sq, tube_jet_mul_at p hx hsq h₂, tube_jet_mul_at p hx h₁ h₁, Pi.mul_apply, sq,
    smul_add, smul_smul, ← add_smul, ← two_mul, mul_comm (v (p.X x)), mul_assoc]

private theorem tube_jet_local (hu : ∃ K, LipschitzOnWith K u M)
    (hv : ∀ y ∈ M, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K v (M ∩ V)) :
    LocallyLipschitzOn M u ∧ LocallyLipschitzOn M v := by
  obtain ⟨K,hK⟩ := hu
  refine ⟨fun _ _ => ⟨K,M,self_mem_nhdsWithin,hK⟩,?_⟩
  intro y hy
  obtain ⟨V,hV,L,hL⟩ := hv y hy
  exact ⟨L,M ∩ V,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hV),hL⟩

/-- Differentiate a Lipschitz cutoff times a locally Lipschitz field. -/
theorem tube_product_jet (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hu : ∃ K, LipschitzOnWith K u M)
    (hv : ∀ y ∈ M, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K v (M ∩ V)) :
    ∀ᵐ y ∂(surfaceMeasure E3).restrict M, (svJet M N (u * v) y).2 =
      u y • (svJet M N v y).2 + v y • (svJet M N u y).2 := by
  obtain ⟨h₁,h₂⟩ := tube_jet_local hu hv
  exact (tube_product_jets hcov h₁ h₂).mono fun _ h => h.1

/-- Differentiate the squared cutoff times a locally Lipschitz field. -/
theorem tube_square_product_jet (hcov : ∀ y ∈ M, ∃ p : SVPatch M N, y ∈ p.O)
    (hu : ∃ K, LipschitzOnWith K u M)
    (hv : ∀ y ∈ M, ∃ V ∈ 𝓝 y, ∃ K, LipschitzOnWith K v (M ∩ V)) :
    ∀ᵐ y ∂(surfaceMeasure E3).restrict M, (svJet M N (u ^ 2 * v) y).2 =
      u y ^ 2 • (svJet M N v y).2 + (2 * u y * v y) • (svJet M N u y).2 := by
  obtain ⟨h₁,h₂⟩ := tube_jet_local hu hv
  exact (tube_product_jets hcov h₁ h₂).mono fun _ h => h.2

end RemovableSingularityLean.OneSidedCurvature
