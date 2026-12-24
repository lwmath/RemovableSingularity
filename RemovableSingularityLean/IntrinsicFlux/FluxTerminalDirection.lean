/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalEnergy
public import RemovableSingularityLean.IntrinsicFlux.FluxRayContinuous
import RemovableSingularityLean.IntrinsicFlux.FluxTerminalJacobi
import Mathlib.Tactic.Linarith

/-!
# Terminal trace along the chosen fan

§5. At the last minimizing time the length of the
angular derivative is the positive Jacobi factor. Use the same
short interval for both the Jacobi and the curvature comparison.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory

/-- Weight at a last minimizing point, with the angular density at fixed time. -/
@[expose] noncomputable def fluxTerminalWeight (S : Set E3) (s f : E3 → ℝ)
    (X : Q → E3) (q : Q) : ℝ≥0∞ :=
  E (f (X q) ^ 2 * s (X q) * gapBaseCurvature S (X q) ^ 2 * ‖fderiv ℝ X q (0,1)‖)

theorem flux_terminal_direction {S : Set E3} {s f : E3 → ℝ} {A : Q → E3 × E3}
    {l T θ d δ H a : ℝ} {j m : ℝ → ℝ}
    (hs : embedded_surface S) (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (hl : 0 < l) (ht : T ∈ Ico (2*l) (2*d)) (ha : a ∈ Ioc 0 (1/4))
    (hH : 0 ≤ H) (hsmall : H * (2*d)^2 ≤ 1 / 8)
    (hj : j 0 = 0) (hm : m 0 = 1) (hf : LocallyLipschitzOn S f) :
    let γ := fun t => (A (t,θ)).1
    let K := fun t => massGauss S (γ t)
    (∀ t ∈ Ico 0 (2*d), K t ≤ H) →
    (∀ t ∈ Ico 0 (2*d), let L := fderiv ℝ (fun y => (A y).1) (t,θ)
      ⟪L (0,1), L (0,1)⟫ = j t ^ 2 ∧ HasDerivAt j (m t) t ∧
        HasDerivAt m (-K t * j t) t) →
    (∀ t ∈ Icc l T, s (γ t) = l + t ∧ l + t ≤ 5/4 * R S d (γ t)) →
    (∀ᵐ t ∂volume.restrict (Ioc l T), |deriv (f ∘ γ) t| ≤ ‖gapBaseGradient S f (γ t)‖) →
    fluxTerminalWeight S s f (fun q => (A q).1) (T,θ) ≤
      E (4/(a/4)) * ∫⁻ t in Ioc l T, fluxStarEnergy S s f a (γ t) * E (j t) := by
  intro γ K hK hjac he hd
  have ht' : l ≤ T := by linarith only [hl,ht.1]
  have hT := right_mem_Icc.mpr ht'
  have hu : Icc l T ⊆ Ico 0 (2*d) := fun _ h => ⟨hl.le.trans h.1,h.2.trans_lt ht.2⟩
  have hγ : ∀ t ∈ Icc 0 T, MassUnitAt S γ (fun t => (A (t,θ)).2) t :=
    fun t h => (hA t ⟨(neg_lt_zero.mpr hδ).trans_le h.1,h.2.trans_lt ht.2⟩ θ).1
  have hb : a/4 ∈ Ioc (0 : ℝ) (1/16) :=
    ⟨div_pos ha.1 (by norm_num),by linarith only [ha.2]⟩
  obtain ⟨hn,hw⟩ := flux_terminal_jacobi (j := j) (m := m) (l := l) (d := d) hs hγ hl ht.1
    (fun t h => (he t h).2)
    K (fun _ => rfl) ht.2 hH hsmall hj hm hK
    (fun t h => (hjac t h).2.1) (fun t h => (hjac t h).2.2) hb
  obtain ⟨hc,hstar⟩ := flux_terminal_ball (s := s) (l := l) (b := a/4) hs
    (show 0 < d by linarith only [hl,ht',ht.2]) hγ hl ht.1
    (fun t h => (he t h).1) (fun t h => (he t h).2) ha ⟨hb.1,le_rfl⟩
  obtain ⟨⟨L,hL⟩,_⟩ := flux_ray_test (θ := θ) hs hδ hA hl ht.2 hf
  have heq := (hjac T (hu hT)).1
  rw [real_inner_self_eq_norm_sq] at heq
  unfold fluxTerminalWeight
  rw [(sq_eq_sq₀ (norm_nonneg _) hn).mp heq]
  exact flux_terminal_energy (γ := γ) (s := s) (j := j) (f := f) (a := a) hl ht.1 hb
    (he T hT).1 hc hstar
    (fun t h => (hjac t (hu h)).2.1.continuousAt.continuousWithinAt) hn hw hL hd

end RemovableSingularityLean.IntrinsicFlux
