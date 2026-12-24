/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowJacobi

/-!
# Uniform convergence of Jacobi pairs

§2. The parameter may include the starting position, velocity
and a unit direction of variation. Control on the coefficients and initial
values is uniform in all parameters. The parameter set need not be compact.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {F P ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} {S : Set P} {T K b : ℝ}

/-- Uniform coefficient and initial data convergence give uniform convergence
of both entries of the Jacobi system for positive and negative times. -/
theorem tendstoUniformlyOn_jacobi_pair
    {A : ι → P → ℝ → F →L[ℝ] F} {B : P → ℝ → F →L[ℝ] F}
    {X Y : ι → P → ℝ → F} {U V : P → ℝ → F}
    (hK : 1 ≤ K) (hb : 0 ≤ b)
    (hA : ∀ i, ∀ p ∈ S, ∀ s ∈ Icc (-T) T, ‖A i p s‖ ≤ K)
    (hB : ∀ p ∈ S, ∀ s ∈ Icc (-T) T, ‖B p s‖ ≤ K)
    (hx : ∀ i, ∀ p ∈ S, ∀ s ∈ Icc (-T) T, HasDerivAt (X i p) (Y i p s) s)
    (hy : ∀ i, ∀ p ∈ S, ∀ s ∈ Icc (-T) T, HasDerivAt (Y i p) (-(A i p s) (X i p s)) s)
    (hu : ∀ p ∈ S, ∀ s ∈ Icc (-T) T, HasDerivAt (U p) (V p s) s)
    (hv : ∀ p ∈ S, ∀ s ∈ Icc (-T) T, HasDerivAt (V p) (-(B p s) (U p s)) s)
    (hb0 : ∀ p ∈ S, ‖(U p 0, V p 0)‖ ≤ b)
    (hinit : TendstoUniformlyOn (fun i p => (X i p 0, Y i p 0)) (fun p => (U p 0, V p 0)) l S)
    (hlim : TendstoUniformlyOn (fun i q => A i q.1 q.2) (fun q => B q.1 q.2) l
      (S ×ˢ Icc (-T) T)) :
    TendstoUniformlyOn (fun i q => (X i q.1 q.2, Y i q.1 q.2)) (fun q => (U q.1 q.2, V q.1 q.2))
      l (S ×ˢ Icc (-T) T) := by
  let M := b * Real.exp (K * T)
  have hM : 0 ≤ M := mul_nonneg hb (Real.exp_pos _).le
  have hK0 := zero_le_one.trans hK
  have hbound (p : P) (hp : p ∈ S) (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖U p s‖ ≤ M := by
    have hu' := norm_jacobi_pair_le hK (hB p hp) (hu p hp) (hv p hp) (hb0 p hp) hs
    rw [Prod.norm_def] at hu'
    exact ((le_max_left _ _).trans hu').trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hK0)) hb)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hc : Continuous (fun d : ℝ => gronwallBound d K (d * M) T) := by
    simp only [gronwallBound_of_K_ne_0 (zero_lt_one.trans_le hK).ne']
    fun_prop
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), gronwallBound d K (d * M) T < ε :=
    (hc.continuousWithinAt (s := Ioi (0 : ℝ))).eventually
      (gt_mem_nhds (by simpa only [zero_mul, gronwallBound_ε0_δ0] using hε))
  obtain ⟨d, hd, hdε⟩ := (eventually_mem_nhdsWithin.and he).exists
  have hd0 : 0 ≤ d := (mem_Ioi.mp hd).le
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hinit d hd,
    Metric.tendstoUniformlyOn_iff.mp hlim d hd] with i hi ha
  rintro ⟨p, t⟩ ⟨hp, ht⟩
  have h0 := hi p hp
  rw [dist_comm, dist_eq_norm] at h0
  have hab (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖A i p s - B p s‖ ≤ d := by
    rw [← dist_eq_norm, dist_comm]
    exact (ha (p, s) ⟨hp, hs⟩).le
  rw [dist_comm, dist_eq_norm]
  exact (norm_sub_jacobi_pair_le hK hd0 (hA i p hp) hab (hx i p hp) (hy i p hp)
    (hu p hp) (hv p hp) (hbound p hp) h0.le ht).trans_lt
    (((gronwallBound_mono hd0 (mul_nonneg hd0 hM) hK0) (abs_le.mpr ht)).trans_lt hdε)

end RemovableSingularityLean.LocalGeometry
