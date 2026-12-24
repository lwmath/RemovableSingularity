/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxSpinRemainder
public import RemovableSingularityLean.IntrinsicFlux.FluxFrameRates
public import RemovableSingularityLean.IntrinsicFlux.FluxWeakWedge
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalBound
import Mathlib.Tactic.Ring

/-!
# The rotation term in the exterior derivative

§5. Estimate the alternating product dB ∧ dn, which
represents the weak exterior derivative in local coordinates.
The rotation occurs only in the transverse derivative and carries
a minus sign. No second derivative of the unit normal is used.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open Metric Filter Topology FiniteGenus
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ

local notation "D" => fderiv ℝ

/-- The alternating product evaluated in the ordered tangent frame. -/
@[expose] noncomputable def fluxWedge (B : Data → Cov) (N : E3 → E3)
    (E : Fin 2 → E3 → E3) (x : E3) : ℝ :=
  let H := D (fluxMovingCovector B N E) x
  H (E 0 x) (D N x (E 1 x)) - H (E 1 x) (D N x (E 0 x))

theorem flux_wedge_estimate {B : Data → Cov} {S : Set E3} {g : E3 → ℝ}
    {γ V : ℝ → E3} {t m L : ℝ} {E : Fin 2 → E3 → E3}
    (hb : ContDiff ℝ ∞ B) (hs : embedded_surface S) (hg : defines_surface_at 2 g S (γ t))
    (hu : MassUnitAt S γ V t) (hm : ∀ᶠ r in 𝓝 t, γ r ∈ S)
    (hr : ∀ᶠ r in 𝓝 t, E 0 (γ r) = V r)
    (hd : ∀ i, DifferentiableAt ℝ (E i) (γ t))
    (hdiv : fluxHasDiv S (E 0) (γ t) m)
    (he : ∀ᶠ y in 𝓝[S] (γ t), Orthonormal ℝ (fun i => E i y))
    (ht : ∀ᶠ y in 𝓝[S] (γ t), ∀ i, ⟪gapLocalNormal g y,E i y⟫ = 0)
    (hL : ‖D B ((γ t,gapLocalNormal g (γ t)),fun i => E i (γ t))‖ ≤ L) :
    let x := γ t
    let N := gapLocalNormal g
    let e := fun i => E i x
    let p : Data := ((x,N x),e)
    let k := gapBaseCurvature S x
    |fluxWedge B N E x + m * fluxAngularD B p (D N x (e 0))| ≤ 2*L*(k^2+k) := by
  intro x N e p k
  have he' := he.self_of_nhdsWithin hu.1
  have ht' := ht.self_of_nhdsWithin hu.1
  obtain ⟨hc,h₀,h₁⟩ := flux_frame_rates hs hg hu hm hr (hd 0) hdiv he' ht'
  obtain ⟨hN,hn,_⟩ := (gap_local_normal_eventually hg).self_of_nhds
  let H := D (fluxMovingCovector B N E) x
  have hL' := (norm_nonneg _).trans hL
  have hk (i) : ‖D N x (e i)‖ ≤ k := flux_normal_bound hs hu.1 hg (ht' i) (he'.1 i)
  have h (i j) :
      |(H (e i) - ⟪D (E 0) x (e i),e 1⟫ • fluxAngularD B p) (D N x (e j))| ≤
        L * (1+k) * k := by
    have h' := flux_spin_remainder hb hu.1 (hc i) (he'.1 i) hn
      (hN.differentiableAt one_ne_zero) hd he ht hL
    have hsize := h'.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hk i) 1) hL')
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_of_opNorm_le _ hsize _).trans
      (mul_le_mul_of_nonneg_left (hk j) ((norm_nonneg _).trans hsize))
  have ha := h 0 1
  have hb' := h 1 0
  rw [h₀,zero_smul,sub_zero] at ha
  rw [h₁,sub_apply,smul_apply,smul_eq_mul] at hb'
  change |H (e 0) (D N x (e 1)) - H (e 1) (D N x (e 0)) +
    m * fluxAngularD B p (D N x (e 0))| ≤ _
  have hfix (a b c : ℝ) : a - b + c = a - (b - c) := by ring
  rw [hfix]
  exact (abs_sub _ _).trans ((add_le_add ha hb').trans (le_of_eq (by ring)))

end RemovableSingularityLean.IntrinsicFlux
