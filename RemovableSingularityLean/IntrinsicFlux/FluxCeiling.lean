/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
public import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
import RemovableSingularityLean.IntrinsicFlux.FluxScaledGauss
public import RemovableSingularityLean.OneSidedCurvature.MassFlowFan
import RemovableSingularityLean.OneSidedCurvature.MassFlowContinue
import Mathlib.Tactic.Linarith

/-!
# Uniform upper curvature bound on the short fan

§5. Unit speed keeps every ray from the quarter ball in
the half ball up to time twice the cap, even past its cut time.
The same upper bound therefore works across the translated and rescaled family.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric LocalGeometry OneSidedCurvature
open scoped RealInnerProductSpace

local notation "B" => ball (0 : E3) 1

theorem flux_ceiling {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {S : Set E3} {p : E3} {d δ : ℝ} {A : ℝ × ℝ → E3 × E3},
      embedded_surface S → FluxPatchStationary F S → ‖p‖ < 1 / 4 → 0 < δ → d ≤ 1 / 8 →
      MassFlowOn S A (Ioo (-δ) (2 * d)) → (∀ θ, (A (0, θ)).1 = p) →
      ∀ t ∈ Ico 0 (2 * d), ∀ θ, massGauss S (A (t, θ)).1 ≤ H := by
  obtain ⟨H, hH, hc⟩ := flux_scaled_gauss hl hb hh hf hell
  refine ⟨H, hH, ?_⟩
  intro S p d δ A hs hstat hp hδ hd hA h0 t ht θ
  have hseg : Icc 0 t ⊆ Ioo (-δ) (2 * d) :=
    fun _ h => ⟨(neg_lt_zero.mpr hδ).trans_le h.1, h.2.trans_lt ht.2⟩
  have hx := (hA.position (hseg (right_mem_Icc.mpr ht.1)) θ).2.2.1.self_of_nhds
  obtain ⟨c,τ,hpatch,hlocal⟩ := hstat
  refine hc hpatch hs hlocal _ hx ?_
  have h := mass_unit_distance (γ := fun s => (A (s, θ)).1) (V := fun s => (A (s, θ)).2)
    ht.1 (fun s hu => (hA s (hseg hu) θ).1)
  rw [h0] at h
  have hdist := (edist_le_intrinsicEDist _ _ _).trans h
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff ht.1, dist_comm] at hdist
  exact mem_closedBall.mpr ((dist_triangle _ p _).trans ((add_le_add hdist
    (by simpa only [dist_zero_right] using hp.le)).trans (by linarith only [ht.2, hd])))

end RemovableSingularityLean.IntrinsicFlux
