/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowComparison
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Existence from a common family of local flows

§2. Compare pairs of trajectories before passing to the
limit. Compact containment gives a solution of the continuous equation
on the entire closed time interval, without a Lipschitz bound on the
limiting vector field.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι}
  {V : E → E} {W : ι → E → E} {Φ : ι → ℝ → E → E}
  {K U : Set E} {C T : ℝ}

/-- The flow comparison applies to two approximating fields before
any trajectory for the limiting field has been constructed. -/
theorem uniformCauchySeqOn_flow_trajectory
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hlim : TendstoUniformlyOn W V l K)
    (h0 : ∀ i, ∀ x ∈ K, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ K, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hb : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, ‖fderiv ℝ (Φ i τ) x‖ ≤ C)
    {x : E} (hx : x ∈ K)
    (hz : ∀ i, IsIntegralCurveOn (fun s => Φ i s x) (fun _ => W i) (Icc (-T) T))
    (hk : ∀ i, MapsTo (fun s => Φ i s x) (Icc (-T) T) K) :
    UniformCauchySeqOn (fun i s => Φ i s x) l (Icc (-T) T) := by
  intro u hu
  obtain ⟨ε, hε, he⟩ := Metric.mem_uniformity_dist.mp hu
  have hpos : 0 < C * T + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hC hT) zero_lt_one
  let δ := ε / (C * T + 1)
  have hδ : 0 < δ := div_pos hε hpos
  filter_upwards [hlim.uniformCauchySeqOn _ (Metric.dist_mem_uniformity hδ)] with ij hij t ht
  have herr (y : E) (hy : y ∈ K) : ‖W ij.1 y - W ij.2 y‖ ≤ δ :=
    (dist_eq_norm _ _).symm.le.trans (le_of_lt (hij y hy))
  have h := norm_sub_flow_le_of_field_error (hz ij.1) (hk ij.1) (h0 ij.2) (hW ij.2)
    (hlaw ij.2) (hd ij.2) (hb ij.2) herr ht
  rw [h0 ij.1 x hx] at h
  apply he
  rw [dist_eq_norm]
  calc
    ‖Φ ij.1 t x - Φ ij.2 t x‖ ≤ C * δ * |t| := h
    _ ≤ C * δ * T := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg hC hδ.le)
    _ = δ * (C * T) := by rw [mul_comm C, mul_assoc]
    _ < δ * (C * T + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ hpos.ne'

variable [l.NeBot]

/-- Pass to the ODE on the open interval by uniform convergence of the
velocities. Continuity up to the boundary gives both endpoint derivatives. -/
theorem integralCurveOn_of_uniform_limit {a b : ℝ} {Y : ι → ℝ → E} {z : ℝ → E}
    (hab : a < b) (hK : IsCompact K) (hV : ContinuousOn V K)
    (hlim : TendstoUniformlyOn W V l K)
    (hy : ∀ i, IsIntegralCurveOn (Y i) (fun _ => W i) (Icc a b))
    (hk : ∀ i, MapsTo (Y i) (Icc a b) K)
    (hu : TendstoUniformlyOn Y z l (Icc a b)) :
    IsIntegralCurveOn z (fun _ => V) (Icc a b) := by
  have hz : MapsTo z (Icc a b) K :=
    fun t ht => hK.isClosed.mem_of_tendsto (hu.tendsto_at ht) (.of_forall fun i => hk i ht)
  have hc : ContinuousOn z (Icc a b) :=
    hu.continuousOn (Eventually.of_forall fun i => (hy i).continuousOn).frequently
  have hvel : TendstoUniformlyOn (fun i t => W i (Y i t)) (V ∘ z) l (Icc a b) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have he := half_pos hε
    obtain ⟨δ, hδ, he'⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hV) (ε / 2) he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim _ he,
      Metric.tendstoUniformlyOn_iff.mp hu _ hδ] with i hi hi' t ht
    exact (dist_triangle _ (V (Y i t)) _).trans_lt
      ((add_lt_add (he' _ (hz ht) _ (hk i ht) (hi' _ ht)) (hi _ (hk i ht))).trans_eq
        (add_halves ε))
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt z (V (z t)) t :=
    hasDerivAt_of_tendstoUniformlyOn (f := Y) isOpen_Ioo (hvel.mono Ioo_subset_Icc_self)
      (.of_forall fun i s hs => (hy i s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
      (fun s hs => hu.tendsto_at (Ioo_subset_Icc_self hs)) ht
  have hcl := closure_Ioo hab.ne
  intro t ht
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hcl]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (convex_Ioo a b) isOpen_Ioo
    (fun s hs => (hc s (hcl ▸ hs)).mono Ioo_subset_Icc_self) ?_
  have hder : Tendsto (fun s => deriv z s) (𝓝[Ioo a b] t) (𝓝 (V (z t))) := by
    refine (tendsto_nhdsWithin_mono_left Ioo_subset_Icc_self
      ((hV.comp hc hz) t ht)).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun s hs => (hd s hs).deriv.symm
  simp only [← toSpanSingleton_deriv]
  have hspan : Continuous (fun v : E => (1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := ℝ) (F := E)).continuous_right
  exact hspan.continuousAt.tendsto.comp hder

/-- Construct the solution family for every initial point of U from
approximating trajectories confined to the same compact set K. The
convergence is simultaneous in initial point and time. -/
theorem exists_flow_of_uniform_field_approximation
    (hC : 0 ≤ C) (hT : 0 < T) (hK : IsCompact K) (hV : ContinuousOn V K)
    (hlim : TendstoUniformlyOn W V l K)
    (h0 : ∀ i, ∀ x ∈ K, Φ i 0 x = x)
    (hW : ∀ i, ∀ x ∈ K, HasDerivAt (fun r => Φ i r x) (W i x) 0)
    (hlaw : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      ∀ᶠ r in 𝓝 (0 : ℝ), Φ i (τ - r) (Φ i r x) = Φ i τ x)
    (hd : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K,
      DifferentiableAt ℝ (Function.uncurry (Φ i)) (τ, x))
    (hb : ∀ i, ∀ τ ∈ Icc (-T) T, ∀ x ∈ K, ‖fderiv ℝ (Φ i τ) x‖ ≤ C)
    (hsub : U ⊆ K)
    (hz : ∀ i, ∀ x ∈ U, IsIntegralCurveOn (fun s => Φ i s x) (fun _ => W i) (Icc (-T) T))
    (hk : ∀ i, ∀ x ∈ U, MapsTo (fun s => Φ i s x) (Icc (-T) T) K) :
    ∃ Ψ : ℝ → E → E, (∀ x ∈ U, Ψ 0 x = x) ∧
      (∀ x ∈ U, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) (Icc (-T) T)) ∧
      (∀ x ∈ U, MapsTo (fun s => Ψ s x) (Icc (-T) T) K) ∧
      TendstoUniformlyOn (fun i => Function.uncurry (Φ i)) (Function.uncurry Ψ) l
        (Icc (-T) T ×ˢ U) := by
  let Ψ := fun t x => limUnder l (fun i => Φ i t x)
  have hc (x : E) (hx : x ∈ U) :=
    uniformCauchySeqOn_flow_trajectory hC hT.le hlim h0 hW hlaw hd hb (hsub hx)
      (fun i => hz i x hx) (fun i => hk i x hx)
  have hpt (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      Ψ t x ∈ K ∧ Tendsto (fun i => Φ i t x) l (𝓝 (Ψ t x)) := by
    have hm : K ∈ map (fun i => Φ i t x) l :=
      mem_map.mpr (show ∀ᶠ i in l, Φ i t x ∈ K from .of_forall fun i => hk i x hx ht)
    obtain ⟨y, hy, hty⟩ := hK.isComplete _ ((hc x hx).cauchy_map ht) (le_principal_iff.mpr hm)
    have h : Tendsto (fun i => Φ i t x) l (𝓝 y) := hty
    rw [show Ψ t x = y from h.limUnder_eq]
    exact ⟨hy, h⟩
  have hinit (x : E) (hx : x ∈ U) : Ψ 0 x = x :=
    (show Tendsto (fun i => Φ i 0 x) l (𝓝 x) from
      tendsto_const_nhds.congr' (.of_forall fun i => (h0 i _ (hsub hx)).symm)).limUnder_eq
  have hstay (x : E) (hx : x ∈ U) : MapsTo (fun s => Ψ s x) (Icc (-T) T) K :=
    fun t ht => (hpt x hx t ht).1
  have hsol (x : E) (hx : x ∈ U) :
      IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) (Icc (-T) T) :=
    integralCurveOn_of_uniform_limit (neg_lt_self hT) hK hV hlim
      (fun i => hz i x hx) (fun i => hk i x hx)
      ((hc x hx).tendstoUniformlyOn_of_tendsto fun t ht => (hpt x hx t ht).2)
  refine ⟨Ψ, hinit, hsol, hstay, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  have hu := tendstoUniformlyOn_flow_of_tendstoUniformlyOn_field hC hT.le hlim h0 hW hlaw hd hb
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  change dist (Ψ t x) (Φ i t x) < ε
  simpa only [hinit x hx] using
    hi (fun s => Ψ s x, t) ⟨⟨hsol x hx, hstay x hx⟩, ht⟩

end RemovableSingularityLean.LocalGeometry
