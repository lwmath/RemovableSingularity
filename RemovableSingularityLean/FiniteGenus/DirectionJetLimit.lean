/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Joint continuity of the spatial differential

§3. A common spatial Hölder bound lets one approximate the differential
in each fixed direction by a single difference quotient for all nearby parameters
and all nearby spatial points.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Filter Topology Metric Set

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Estimate the differential at a moving point using an increment based at the fixed center. -/
private theorem direction_jet_approx {f : Plane → Plane} {b y v : Plane} {r t M : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hy : y ∈ ball b r) (hv : b + t • v ∈ ball b r)
    (hf : ∀ z ∈ ball b r, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ ball b r, ‖fderiv ℝ f z - fderiv ℝ f b‖ ≤ M) :
    dist (fderiv ℝ f y v) (t⁻¹ • (f (b + t • v) - f b)) ≤ (M + M) * ‖v‖ := by
  have hosc (z) (hz : z ∈ ball b r) : ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ M + M := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le_of_le (hb z hz) (hb y hy)
  have h := (convex_ball b r).norm_image_sub_le_of_norm_fderiv_le'
    hf hosc (mem_ball_self hr) hv
  rw [add_sub_cancel_left, map_smul, norm_smul, mul_left_comm] at h
  rw [dist_comm, dist_eq_norm, ← mul_le_mul_iff_right₀ (norm_pos_iff.mpr ht.ne'),
    ← norm_smul, smul_sub, smul_inv_smul₀ ht.ne']
  exact h

/-- Continuity of the spatial differential from continuity of the values and a uniform
half-Hölder estimate at the center. The parameter space needs no metric. -/
theorem direction_jet_limit {P : Type*} [TopologicalSpace P] {a : P} {b : Plane}
    {g : P → Plane → Plane} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ᶠ q : P × Plane in 𝓝 (a,b), ContinuousAt (Function.uncurry g) q ∧
      DifferentiableAt ℝ (g q.1) q.2)
    (hm : ∀ᶠ p in 𝓝 a, ∀ y : Plane, dist y b < 1 / 32 →
      ‖fderiv ℝ (g p) y - fderiv ℝ (g p) b‖ ≤ C * Real.sqrt (dist y b)) :
    ContinuousAt (fun q : P × Plane => fderiv ℝ (g q.1) q.2) (a,b) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hV (ball_mem_nhds b (show (0 : ℝ) < 1 / 32 by norm_num)))
  apply continuousAt_clm_apply.mpr
  intro v
  apply continuousAt_of_locally_uniform_approx_of_continuousAt
  intro u hu
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hu
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), (C * Real.sqrt r + C * Real.sqrt r) * ‖v‖ < ε := by
    have hc := (continuousAt_const (y := C)).mul (Real.continuous_sqrt.continuousAt (x := 0))
    exact ((hc.add hc).mul continuousAt_const).eventually_lt continuousAt_const (by simpa)
  obtain ⟨r, hr, herr, hrR⟩ := (hsmall.and (gt_mem_nhds hR)).exists_gt
  have hball := (ball_subset_ball (x := b) (le_of_lt hrR)).trans hRV
  have hstep : ∀ᶠ t : ℝ in 𝓝 0, b + t • v ∈ ball b r := by
    have hc : ContinuousAt (fun t : ℝ => b + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact hc.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using ball_mem_nhds b hr)
  obtain ⟨t, ht, hv⟩ := hstep.exists_gt
  refine ⟨_, prod_mem_nhds (inter_mem hU hm) (ball_mem_nhds b hr),
    fun q => t⁻¹ • (g q.1 (b + t • v) - g q.1 b), ?_, ?_⟩
  · have hc (z : Plane) (hz : z ∈ ball b r) :
        ContinuousAt (fun q : P × Plane => g q.1 z) (a,b) :=
      (hUV (a := (a,z)) ⟨mem_of_mem_nhds hU, (hball hz).1⟩).1.comp
        (x := (a,b)) (f := fun q : P × Plane => (q.1,z))
        (continuousAt_fst.prodMk continuousAt_const)
    exact ((hc _ hv).sub (hc b (mem_ball_self hr))).const_smul t⁻¹
  · rintro ⟨p, y⟩ ⟨⟨hp, hm'⟩, hy⟩
    refine hsub (lt_of_le_of_lt (direction_jet_approx hr ht hy hv ?_ ?_) herr)
    · exact fun z hz => (hUV (a := (p,z)) ⟨hp, (hball hz).1⟩).2
    · intro z hz
      exact (hm' z (hball hz).2).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mem_ball.mp hz).le) hC)

end RemovableSingularityLean.FiniteGenus
