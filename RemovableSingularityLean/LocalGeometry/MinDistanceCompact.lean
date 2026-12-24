/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinDistance
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Attaining the intrinsic distance in a compact region

§2. The endpoints reachable in time `T` by 1-Lipschitz paths in a
compact region form a compact set. Truncating short competitors at `T`
puts the desired endpoint in its closure when `T` is the intrinsic distance.
This uses pointwise compactness and closedness of the Lipschitz bound.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set OneSidedCurvature

variable {S K : Set E3} {x y : E3} {T R : ℝ}

private theorem isCompact_short_path_endpoints (x : E3) (ht : 0 ≤ T) (hk : IsCompact K) :
    IsCompact {z : E3 | ∃ γ : ℝ → E3, γ 0 = x ∧ γ T = z ∧
      MapsTo γ (Icc 0 T) K ∧ LipschitzOnWith 1 γ (Icc 0 T)} := by
  let A := {γ : ℝ → E3 | ∀ t, γ t ∈ K} ∩
    ({γ : ℝ → E3 | γ 0 = x} ∩ {γ : ℝ → E3 | LipschitzOnWith 1 γ (Icc 0 T)})
  have hA : IsCompact A :=
    (isCompact_pi_infinite fun _ => hk).inter_right
      ((isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_setOfPred_lipschitzOnWith 1 (Icc 0 T)))
  suffices (fun γ : ℝ → E3 => γ T) '' A = {z : E3 | ∃ γ : ℝ → E3, γ 0 = x ∧ γ T = z ∧
      MapsTo γ (Icc 0 T) K ∧ LipschitzOnWith 1 γ (Icc 0 T)} by
    rw [← this]
    exact hA.image (continuous_apply T)
  ext z
  constructor
  · rintro ⟨γ, ⟨hγ, hx, hlip⟩, rfl⟩
    exact ⟨γ, hx, rfl, fun {t} _ => hγ t, hlip⟩
  · rintro ⟨γ, hx, hz, hγ, hlip⟩
    let η := fun t => if t ∈ Icc 0 T then γ t else x
    have he : EqOn η γ (Icc 0 T) := fun _ h => ite_eq_left h
    refine ⟨η, ⟨?_, (he (left_mem_Icc.mpr ht)).trans hx, ?_⟩,
      (he (right_mem_Icc.mpr ht)).trans hz⟩
    · intro t
      by_cases h : t ∈ Icc 0 T
      · exact (he h).symm ▸ hγ h
      · rw [show η t = x from ite_eq_right h, ← hx]
        exact hγ (left_mem_Icc.mpr ht)
    · intro s hs t hmem
      rw [he hs, he hmem]
      exact hlip hs hmem

private theorem mapsTo_of_short_path {γ : ℝ → E3} {L : ℝ}
    (hstay : ∀ z ∈ S, intrinsicEDist S x z < ENNReal.ofReal R → z ∈ K)
    (hl : L < R) (hx : γ 0 = x) (hγ : MapsTo γ (Icc 0 L) S)
    (hlip : LipschitzOnWith 1 γ (Icc 0 L)) : MapsTo γ (Icc 0 L) K := by
  intro t ht
  apply hstay _ (hγ ht)
  have hsub : Icc 0 t ⊆ Icc 0 L := Icc_subset_Icc_right ht.2
  have hb := intrinsicEDist_le_of_lipschitzOnWith ht.1 (hγ.mono_left hsub) (hlip.mono hsub)
  rw [hx, NNReal.coe_one, one_mul] at hb
  exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr (ht.2.trans_lt hl))

/-- If the intrinsic ball of radius `R` about `x` lies in a compact subset of
the surface, each point at intrinsic distance `T < R` is reached in time `T`
by a 1-Lipschitz path in that subset. The case `T = 0` is included. -/
theorem exists_min_path_of_intrinsicEDist (h : intrinsicEDist S x y = ENNReal.ofReal T)
    (ht : 0 ≤ T) (htr : T < R) (hk : IsCompact K) (hks : K ⊆ S)
    (hstay : ∀ z ∈ S, intrinsicEDist S x z < ENNReal.ofReal R → z ∈ K) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ γ T = y ∧
      MapsTo γ (Icc 0 T) K ∧ LipschitzOnWith 1 γ (Icc 0 T) := by
  apply (isCompact_short_path_endpoints x ht hk).isClosed.closure_subset (a := y)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hb : intrinsicEDist S x y < ENNReal.ofReal (min (T + ε) R) := by
    rw [h, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
    exact lt_min (lt_add_of_pos_right _ hε) htr
  obtain ⟨L, γ, hL, hlt, hx, hy, hs, hlip⟩ := exists_short_path_of_intrinsicEDist_lt hb
  have hγ := mapsTo_of_short_path hstay (lt_min_iff.mp hlt).2 hx hs hlip
  have hle : T ≤ L := by
    have hd := intrinsicEDist_le_of_lipschitzOnWith hL (hγ.mono_right hks) hlip
    rwa [hx, hy, h, NNReal.coe_one, one_mul, ENNReal.ofReal_le_ofReal_iff hL] at hd
  have hsub : Icc 0 T ⊆ Icc 0 L := Icc_subset_Icc_right hle
  refine ⟨γ T, ⟨γ, hx, rfl, hγ.mono_left hsub, hlip.mono hsub⟩, ?_⟩
  rw [← hy]
  refine (hlip.dist_le_mul L (right_mem_Icc.mpr hL) T ⟨ht, hle⟩).trans_lt ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact sub_lt_iff_lt_add'.mpr (lt_min_iff.mp hlt).1

end RemovableSingularityLean.LocalGeometry
