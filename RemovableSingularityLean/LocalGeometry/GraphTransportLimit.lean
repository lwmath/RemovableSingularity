/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowJacobi
public import RemovableSingularityLean.LocalGeometry.GraphTransport

/-!
# Dependence of parallel transport on the coefficients

§2. Uniform convergence of the initial frames and of the
coefficient matrices yields uniform convergence of the transported frames,
for both signs of time. Only the limiting coefficient
and limiting initial value require bounds.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T t K b : ℝ}

section Estimates

variable {A B : ℝ → E →L[ℝ] E} {P Q : ℝ → F →L[ℝ] E}

/-- Operator norm estimate in either time direction. -/
theorem norm_graph_transport_le
    (hA : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ K)
    (hP : ∀ s ∈ Icc (-T) T, HasDerivAt P ((A s).comp (P s)) s)
    (h0 : ‖P 0‖ ≤ b) (ht : t ∈ Icc (-T) T) :
    ‖P t‖ ≤ b * Real.exp (K * |t|) := by
  rw [← gronwallBound_ε0]
  refine norm_le_gronwallBound_both hP ?_ h0 ht
  intro s hs
  rw [add_zero]
  exact ((A s).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))

/-- The coefficient error acts on the reference frame. -/
theorem norm_sub_graph_transport_le {a δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ s ∈ Icc (-T) T, ‖A s‖ ≤ K)
    (hAB : ∀ s ∈ Icc (-T) T, ‖A s - B s‖ ≤ δ)
    (hP : ∀ s ∈ Icc (-T) T, HasDerivAt P ((A s).comp (P s)) s)
    (hQ : ∀ s ∈ Icc (-T) T, HasDerivAt Q ((B s).comp (Q s)) s)
    (hb : ∀ s ∈ Icc (-T) T, ‖Q s‖ ≤ b)
    (h0 : ‖P 0 - Q 0‖ ≤ a) (ht : t ∈ Icc (-T) T) :
    ‖P t - Q t‖ ≤ gronwallBound a K (δ * b) |t| := by
  refine norm_le_gronwallBound_both (fun s hs => (hP s hs).sub (hQ s hs)) ?_ h0 ht
  intro s hs
  have he : (A s).comp (P s) - (B s).comp (Q s) =
      (A s).comp (P s - Q s) + (A s - B s).comp (Q s) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, sub_add_sub_cancel]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((A s).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))
  · exact ((A s - B s).opNorm_comp_le _).trans
      (mul_le_mul (hAB s hs) (hb s hs) (norm_nonneg _) hδ)

end Estimates

/-- Stability in operator norm, uniformly in the initial parameter and time.
The parameter set may be noncompact. -/
theorem tendstoUniformlyOn_graph_transport {ι Z : Type*} {l : Filter ι} {S : Set Z}
    {A : ι → Z → ℝ → E →L[ℝ] E} {B : Z → ℝ → E →L[ℝ] E}
    {P : ι → Z → ℝ → F →L[ℝ] E} {Q : Z → ℝ → F →L[ℝ] E}
    (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hB : ∀ p ∈ S, ∀ s ∈ Icc (-T) T, ‖B p s‖ ≤ K)
    (hP : ∀ i, ∀ p ∈ S, ∀ s ∈ Icc (-T) T,
      HasDerivAt (P i p) ((A i p s).comp (P i p s)) s)
    (hQ : ∀ p ∈ S, ∀ s ∈ Icc (-T) T, HasDerivAt (Q p) ((B p s).comp (Q p s)) s)
    (hb0 : ∀ p ∈ S, ‖Q p 0‖ ≤ b)
    (hinit : TendstoUniformlyOn (fun i p => P i p 0) (fun p => Q p 0) l S)
    (hlim : TendstoUniformlyOn (fun i q => A i q.1 q.2) (fun q => B q.1 q.2) l
      (S ×ˢ Icc (-T) T)) :
    TendstoUniformlyOn (fun i q => P i q.1 q.2) (fun q => Q q.1 q.2) l
      (S ×ˢ Icc (-T) T) := by
  let M := b * Real.exp (K * T)
  have hM : 0 ≤ M := mul_nonneg hb (Real.exp_pos _).le
  have hbound (p : Z) (hp : p ∈ S) (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖Q p s‖ ≤ M :=
    (norm_graph_transport_le (hB p hp) (hQ p hp) (hb0 p hp) hs).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hK)) hb)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hK' : 0 < K + 1 := by positivity
  have hc : Continuous (fun d : ℝ => gronwallBound d (K + 1) (d * M) T) := by
    simp only [gronwallBound_of_K_ne_0 hK'.ne']
    fun_prop
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), gronwallBound d (K + 1) (d * M) T < ε :=
    (hc.continuousWithinAt (s := Ioi (0 : ℝ))).eventually
      (gt_mem_nhds (by simpa only [zero_mul, gronwallBound_ε0_δ0] using hε))
  have hi : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨d, ⟨hd, hd1⟩, hdε⟩ := (hi.and he).exists
  have hd0 := hd.le
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hinit d hd,
    Metric.tendstoUniformlyOn_iff.mp hlim d hd] with i hi ha
  rintro ⟨p, t⟩ ⟨hp, ht⟩
  have h0 := hi p hp
  rw [dist_comm, dist_eq_norm] at h0
  have hab (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖A i p s - B p s‖ ≤ d := by
    rw [← dist_eq_norm, dist_comm]
    exact (ha (p, s) ⟨hp, hs⟩).le
  have hA (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖A i p s‖ ≤ K + 1 := by
    have := norm_sub_norm_le (A i p s) (B p s)
    linarith [hab s hs, hB p hp s hs]
  rw [dist_comm, dist_eq_norm]
  exact (norm_sub_graph_transport_le hd0 hA hab (hP i p hp) (hQ p hp) (hbound p hp)
    h0.le ht).trans_lt
    (((gronwallBound_mono hd0 (mul_nonneg hd0 hM) hK'.le) (abs_le.mpr ht)).trans_lt hdε)

end RemovableSingularityLean.LocalGeometry
