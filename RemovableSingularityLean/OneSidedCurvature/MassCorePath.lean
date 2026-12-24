/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Radius

/-!
# A short intrinsic path stays on the graphical sheet

§4. Scale a path shorter than the prescribed radius about its
initial point. Its projection stays in the graph domain. Local inversion
and continuity propagate the graph identity to its endpoint.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology
open scoped ENNReal NNReal unitInterval

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The graph through the center recovers every point at intrinsic distance
strictly below its projected radius divided by the scale. -/
theorem mass_core_path {S : Set E3} {p y : E3} {Q s : ℝ} {G : Plane → E3}
    {P : E3 →L[ℝ] Plane} (hq : 0 < Q) (hP : LipschitzWith 1 P) (h0 : G 0 = 0)
    (hg : ContinuousOn G (ball 0 s))
    (hinv : ∀ a ∈ ball 0 s, ∀ᶠ z in 𝓝 (G a), p + Q⁻¹ • z ∈ S → G (P z) = z)
    (hy : intrinsicEDist S p y < ENNReal.ofReal (s / Q)) :
    G (P (Q • (y - p))) = Q • (y - p) := by
  have hs : 0 < s / Q := ENNReal.ofReal_pos.mp (bot_le.trans_lt hy)
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hy
  obtain ⟨hS, hlen⟩ := iInf_lt_iff.mp hγ
  let c : I → E3 := fun u => Q • (γ u - p)
  have hc : Continuous c := (γ.continuous.sub (continuous_const (y := p))).const_smul Q
  have hball (u : I) : P (c u) ∈ ball (0 : Plane) s := by
    have hu := (eVariationOn.edist_le γ.extend u.property (left_mem_Icc.mpr zero_le_one)).trans_lt hlen
    rw [γ.extend_extends', γ.extend_zero, edist_dist, dist_eq_norm,
      ENNReal.ofReal_lt_ofReal_iff hs] at hu
    have hp := hP.dist_le_mul (c u) 0
    rw [map_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at hp
    refine mem_ball_zero_iff.mpr (hp.trans_lt ?_)
    unfold c
    rw [norm_smul, Real.norm_of_nonneg hq.le]
    exact (lt_div_iff₀' hq).mp hu
  let D := {u : I | G (P (c u)) = c u}
  have hclosed : IsClosed D :=
    isClosed_eq (hg.comp_continuous (P.continuous.comp hc) hball) hc
  have hopen : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
    have h := hinv _ (hball u)
    rw [show G (P (c u)) = c u from hu] at h
    filter_upwards [hc.continuousAt.eventually h] with v hv
    apply hv
    simp only [c, inv_smul_smul₀ hq.ne', add_sub_cancel]
    exact hS (mem_range_self v)
  have hstart : (0 : I) ∈ D := by
    simp only [D, mem_ofPred_eq, c, γ.source, sub_self, smul_zero, map_zero, h0]
  have hall := (show IsClopen D from ⟨hclosed, hopen⟩).eq_univ ⟨0, hstart⟩
  have hend : (1 : I) ∈ D := hall.symm ▸ mem_univ _
  simpa only [D, mem_ofPred_eq, c, γ.target] using hend

end RemovableSingularityLean.OneSidedCurvature
