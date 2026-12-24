/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.ODE.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Comparing solutions with smooth local flows

§2. Differentiate the local flow law to cancel the velocity
of the approximating field. Recentring the backward flow at the target
time gives a comparison for either sign of time, using just the bound on
the spatial differential along the intermediate states.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V W : E → E} {Φ : ℝ → E → E} {z : ℝ → E} {I : Set ℝ} {s t : ℝ}

/-- The flow law near zero annihilates the joint direction given by
decreasing time and moving the initial point along the field. -/
theorem flow_derivative_cancel {τ : ℝ} {x : E}
    (h0 : Φ 0 x = x) (hW : HasDerivAt (fun r => Φ r x) (W x) 0)
    (hlaw : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (τ - r) (Φ r x) = Φ τ x)
    (hd : DifferentiableAt ℝ (Function.uncurry Φ) (τ, x)) :
    fderiv ℝ (Function.uncurry Φ) (τ, x) (-1, W x) = 0 := by
  have hc := ((hasDerivAt_id' (0 : ℝ)).const_sub τ).prodMk hW
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc
    (by simp only [sub_zero, h0])
  exact (he.congr_of_eventuallyEq
    (show (fun _ : ℝ => Φ τ x) =ᶠ[𝓝 0] _ from hlaw.mono fun _ hr => hr.symm)).unique
      (hasDerivAt_const _ _)

/-- Hold the target time fixed and vary the point on the limiting trajectory.
The derivative depends only on the defect of the two vector fields. -/
theorem hasDerivWithinAt_flow_recenter
    (hz : HasDerivWithinAt z (V (z s)) I s)
    (h0 : Φ 0 (z s) = z s)
    (hW : HasDerivAt (fun r => Φ r (z s)) (W (z s)) 0)
    (hlaw : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (t - s - r) (Φ r (z s)) = Φ (t - s) (z s))
    (hd : DifferentiableAt ℝ (Function.uncurry Φ) (t - s, z s)) :
    HasDerivWithinAt (fun r => Φ (t - r) (z r))
      (fderiv ℝ (Φ (t - s)) (z s) (V (z s) - W (z s))) I s := by
  let D := fderiv ℝ (Function.uncurry Φ) (t - s, z s)
  have hc : D (-1, W (z s)) = 0 := flow_derivative_cancel h0 hW hlaw hd
  have hx : fderiv ℝ (Φ (t - s)) (z s) = D.comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hd.hasFDerivAt.comp (z s) (hasFDerivAt_prodMk_right (t - s) (z s))).fderiv
  have h := hd.hasFDerivAt.comp_hasDerivWithinAt s
    (((hasDerivAt_id' s).const_sub t).hasDerivWithinAt.prodMk hz)
  have he : D (-1, V (z s)) = fderiv ℝ (Φ (t - s)) (z s) (V (z s) - W (z s)) := by
    rw [hx, ← sub_zero (D _), ← hc, ← map_sub]
    simp only [Prod.mk_sub_mk, sub_self]
    rfl
  rw [← he]
  exact h

/-- The derivative of the backward flow along a solution of the other ODE. -/
theorem hasDerivAt_flow_backward
    (hz : HasDerivAt z (V (z s)) s)
    (h0 : Φ 0 (z s) = z s)
    (hW : HasDerivAt (fun r => Φ r (z s)) (W (z s)) 0)
    (hlaw : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (-s - r) (Φ r (z s)) = Φ (-s) (z s))
    (hd : DifferentiableAt ℝ (Function.uncurry Φ) (-s, z s)) :
    HasDerivAt (fun r => Φ (-r) (z r))
      (fderiv ℝ (Φ (-s)) (z s) (V (z s) - W (z s))) s := by
  simpa only [zero_sub, hasDerivWithinAt_univ] using
    hasDerivWithinAt_flow_recenter (t := 0) (I := univ) hz.hasDerivWithinAt h0 hW
      (by simpa only [zero_sub] using hlaw) (by simpa only [zero_sub] using hd)

variable {K : Set E} {C T δ : ℝ}

/-- The error is at most the product of the differential bound, the field
error and the elapsed time. Only states visited by the solution need lie in K. -/
theorem norm_sub_flow_le_of_field_error
    (hz : IsIntegralCurveOn z (fun _ => V) (Icc (-T) T))
    (hK : MapsTo z (Icc (-T) T) K)
    (h0 : ∀ x ∈ K, Φ 0 x = x)
    (hW : ∀ x ∈ K, HasDerivAt (fun r => Φ r x) (W x) 0)
    (hlaw : ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ (τ - r) (Φ r x) = Φ τ x)
    (hd : ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, DifferentiableAt ℝ (Function.uncurry Φ) (τ, x))
    (hb : ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, ‖fderiv ℝ (Φ τ) x‖ ≤ C)
    (he : ∀ x ∈ K, ‖V x - W x‖ ≤ δ) (ht : t ∈ Icc (-T) T) :
    ‖z t - Φ t (z 0)‖ ≤ C * δ * |t| := by
  have ht' : |t| ≤ T := abs_le.mpr ht
  have hT := (abs_nonneg t).trans ht'
  have hu : uIcc 0 t ⊆ Icc (-T) T := uIcc_subset_Icc ⟨neg_nonpos.mpr hT, hT⟩ ht
  have hτ (s : ℝ) (hs : s ∈ uIcc 0 t) : t - s ∈ Icc (-T) T := by
    exact abs_le.mp ((abs_sub_right_of_mem_uIcc hs).trans (by rwa [sub_zero]))
  let D := fun s => fderiv ℝ (Φ (t - s)) (z s) (V (z s) - W (z s))
  have hd' (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivWithinAt (fun r => Φ (t - r) (z r)) (D s) (uIcc 0 t) s := by
    have hx := hK (hu hs)
    exact hasDerivWithinAt_flow_recenter ((hz s (hu hs)).mono hu) (h0 _ hx) (hW _ hx)
      (hlaw _ (hτ s hs) _ hx) (hd _ (hτ s hs) _ hx)
  have hb' (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖D s‖ ≤ C * δ := by
    have hx := hK (hu hs)
    have hC := hb _ (hτ s hs) _ hx
    exact ((fderiv ℝ (Φ (t - s)) (z s)).le_opNorm _).trans
      (mul_le_mul hC (he _ hx) (norm_nonneg _) ((norm_nonneg _).trans hC))
  simpa only [sub_self, sub_zero, h0 _ (hK ht), Real.norm_eq_abs] using
    (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hd' hb'
      left_mem_uIcc right_mem_uIcc

variable {ι : Type*} {l : Filter ι} {W : ι → E → E} {Φ : ι → ℝ → E → E}

/-- Convergence is simultaneous in time and in all solutions contained in
the controlled region. The limiting field need not be Lipschitz. -/
theorem tendstoUniformlyOn_flow_of_tendstoUniformlyOn_field
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hlim : TendstoUniformlyOn W V l K)
    (h0 : ∀ i, ∀ x ∈ K, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ K, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hb : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, ‖fderiv ℝ (Φ i τ) x‖ ≤ C) :
    TendstoUniformlyOn (fun i (p : (ℝ → E) × ℝ) => Φ i p.2 (p.1 0)) (fun p => p.1 p.2) l
      ({z | IsIntegralCurveOn z (fun _ => V) (Icc (-T) T) ∧ MapsTo z (Icc (-T) T) K} ×ˢ
        Icc (-T) T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hpos : 0 < C * T + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hC hT) zero_lt_one
  let δ := ε / (C * T + 1)
  have hδ : 0 < δ := div_pos hε hpos
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with i hi
  rintro ⟨z, t⟩ ⟨⟨hz, hk⟩, ht⟩
  have he (x : E) (hx : x ∈ K) : ‖V x - W i x‖ ≤ δ :=
    (dist_eq_norm _ _).symm.le.trans (hi x hx).le
  rw [dist_eq_norm]
  calc
    ‖z t - Φ i t (z 0)‖ ≤ C * δ * |t| :=
      norm_sub_flow_le_of_field_error hz hk (h0 i) (hW i) (hlaw i) (hd i) (hb i) he ht
    _ ≤ C * δ * T := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg hC hδ.le)
    _ = δ * (C * T) := by rw [mul_comm C, mul_assoc]
    _ < δ * (C * T + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ hpos.ne'

/-- Two solutions with the same initial value agree throughout their
common controlled interval, by uniqueness of the approximating limit. -/
theorem integralCurve_eq_of_flow_approximation [l.NeBot]
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hlim : TendstoUniformlyOn W V l K)
    (h0 : ∀ i, ∀ x ∈ K, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ K, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hb : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, ‖fderiv ℝ (Φ i τ) x‖ ≤ C)
    {w : ℝ → E}
    (hz : IsIntegralCurveOn z (fun _ => V) (Icc (-T) T)) (hKz : MapsTo z (Icc (-T) T) K)
    (hw : IsIntegralCurveOn w (fun _ => V) (Icc (-T) T)) (hKw : MapsTo w (Icc (-T) T) K)
    (he : z 0 = w 0) : EqOn z w (Icc (-T) T) := by
  have hu := tendstoUniformlyOn_flow_of_tendstoUniformlyOn_field hC hT hlim h0 hW hlaw hd hb
  intro t ht
  have hz' : Tendsto (fun i => Φ i t (z 0)) l (𝓝 (z t)) :=
    hu.tendsto_at (x := (z, t)) ⟨⟨hz, hKz⟩, ht⟩
  rw [he] at hz'
  exact tendsto_nhds_unique hz' (hu.tendsto_at (x := (w, t)) ⟨⟨hw, hKw⟩, ht⟩)

end RemovableSingularityLean.LocalGeometry
