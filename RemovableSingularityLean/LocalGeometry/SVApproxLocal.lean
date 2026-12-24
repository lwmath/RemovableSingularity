/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
import RemovableSingularityLean.LocalGeometry.SVJet
import RemovableSingularityLean.LocalGeometry.SVApproxLift
import RemovableSingularityLean.LocalGeometry.SVApproxChart
import RemovableSingularityLean.LocalGeometry.LogGapImage

/-!
# Approximation of normal velocities supported inside one patch

§2. Extend the approximants to the ambient space and
transfer the almost-everywhere convergence back to the surface.
Near the edge of the patch all jets vanish on the surface.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

variable {M W : Set E3} {N : E3 → E3} {u : E3 → ℝ}

private theorem sv_jet_outside {k : Set E3} {y : E3} (hy : y ∈ M)
    (hk : IsCompact k) (hout : y ∉ k) (hs : ∀ z ∈ M, u z ≠ 0 → z ∈ k) :
    svJet M N u y = 0 := by
  refine sv_jet_zero ?_ hy
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hout)] with z hz hz'
  exact not_ne_iff.mp (mt (hs z hz) hz')

private theorem sv_lift_jet (p : SVPatch M N) {w : Plane → ℝ}
    (hw : ContDiff ℝ 1 w) (he : ∀ x ∈ ball 0 p.r, u (p.X x) = w x)
    {x : Plane} (hx : x ∈ ball 0 p.r) :
    svJet M N u (p.X x) = (w x, svGrad p.X w x) := by
  have he' : u ∘ p.X =ᶠ[𝓝 x] w := (isOpen_ball.eventually_mem hx).mono he
  rw [sv_jet_chart p hx ((hw.differentiable one_ne_zero x).congr_of_eventuallyEq he'),
    he x hx]
  simp only [svGrad, he'.fderiv_eq]

/-- Approximate one compactly supported summand of a Lipschitz speed. -/
theorem sv_approx_local (hM : MeasurableSet M) (ho : IsOpen W) (hm : M ⊆ W)
    (p : SVPatch M N) {k : Set E3} (hk : IsCompact k) (hks : k ⊆ M ∩ p.O)
    (hu : ∀ y ∈ M, u y ≠ 0 → y ∈ k) (hl : ∃ C, LipschitzOnWith C u M) :
    ∃ (v : ℕ → E3 → ℝ) (Y : ℕ → E3 → E3) (k : Set E3) (C : ℝ),
      IsCompact k ∧ k ⊆ M ∧
      (∀ n, ContDiff ℝ 1 (v n) ∧ ContDiff ℝ 1 (Y n) ∧ tsupport (Y n) ⊆ W ∧
        (∀ y ∈ M, Y n y = v n y • N y) ∧ (∀ y ∈ M, v n y ≠ 0 → y ∈ k) ∧
        ∀ y ∈ M, ‖svJet M N (v n) y‖ ≤ C) ∧
      (∀ᵐ y ∂(surfaceMeasure E3).restrict M,
        Tendsto (fun n => svJet M N (v n) y) atTop (𝓝 (svJet M N u y))) := by
  obtain ⟨w, K, C, hK, hKb, hC, hw, hlim⟩ := sv_chart_approx p hk hks hu hl
  choose v Y hv using fun n => sv_lift_test ho hm p (hw n).1
    (show HasCompactSupport (w n) from hK.of_isClosed_subset (isClosed_tsupport _) (hw n).2.1)
    ((hw n).2.1.trans hKb)
  let L := p.X '' K
  have hL : IsCompact L := hK.image_of_continuousOn fun x hx =>
    (p.hc x (ball_subset_closedBall (hKb hx))).continuousAt.continuousWithinAt
  have hLs : L ⊆ M ∩ p.O := by rw [p.hiso]; exact image_mono hKb
  have hvs n y (hy : y ∈ M) (hne : v n y ≠ 0) : y ∈ L :=
    image_mono (hw n).2.1 ((hv n).2.2.2.2.2 y hy hne)
  have hz n y (hy : y ∈ M) (h : y ∉ p.O) : svJet M N (v n) y = 0 :=
    sv_jet_outside hy hL (fun hy' => h (hLs hy').2) (hvs n)
  have he n x (hx : x ∈ ball 0 p.r) :
      svJet M N (v n) (p.X x) = (w n x, svGrad p.X (w n) x) :=
    sv_lift_jet p (hw n).1 (hv n).2.2.2.2.1 hx
  refine ⟨v,Y,L,C,hL,hLs.trans inter_subset_left, ?_, ?_⟩
  · intro n
    obtain ⟨hd,hY,ht,hn,-⟩ := hv n
    refine ⟨hd,hY,ht,hn,hvs n,fun y hy => ?_⟩
    by_cases h : y ∈ p.O
    · obtain ⟨x, hx, rfl⟩ := show y ∈ p.X '' ball 0 p.r from p.hiso ▸ ⟨hy,h⟩
      rw [he n x hx]
      exact (hw n).2.2 x hx
    · rwa [hz n y hy h, norm_zero]
  · have hpatch : ∀ᵐ y ∂(surfaceMeasure E3).restrict (M ∩ p.O),
        Tendsto (fun n => svJet M N (v n) y) atTop (𝓝 (svJet M N u y)) := by
      rw [p.hiso]
      have hX : ContDiffOn ℝ 2 p.X (ball 0 p.r) :=
        fun x hx => (p.hc x (ball_subset_closedBall hx)).contDiffWithinAt
      apply (ae_gap_image_iff isOpen_ball ((sv_patch_inj p).mono ball_subset_closedBall)
        hX (fun x hx => p.hi x (ball_subset_closedBall hx)) _).mpr
      filter_upwards [ae_restrict_mem measurableSet_ball, hlim] with x hx h
      simp only [fun n => he n x hx, sv_jet_chart p hx h.1]
      exact h.2
    rw [inter_comm, ← Measure.restrict_restrict' hM] at hpatch
    filter_upwards [ae_restrict_mem hM, (ae_restrict_iff' p.ho.measurableSet).mp hpatch]
      with y hy h
    by_cases h' : y ∈ p.O
    · exact h h'
    · simp only [fun n => hz n y hy h',
        sv_jet_outside hy hk (fun hy' => h' (hks hy').2) hu]
      exact tendsto_const_nhds

end RemovableSingularityLean.LocalGeometry
