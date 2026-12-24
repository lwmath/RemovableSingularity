/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.MinDistance
import Mathlib.Topology.UnitInterval

/-!
# Comparing a locally Lipschitz field along a short path

§6. Every prefix of the unit speed competitor stays inside
the prescribed intrinsic ball. A subdivision subordinate to the local
Lipschitz neighborhoods preserves the constant along the entire path.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Topology Set LocalGeometry OneSidedCurvature
open scoped NNReal

theorem band_path_lip {S : Set E3} {x y : E3} {f : E3 → ℝ} {K : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hd : intrinsicEDist S x y < ENNReal.ofReal r)
    (hl : ∀ z ∈ S, intrinsicEDist S x z < ENNReal.ofReal r →
      ∃ U ∈ 𝓝 z, LipschitzOnWith K f (S ∩ U)) :
    dist (f x) (f y) ≤ (K : ℝ) * r := by
  obtain ⟨L,γ,hL,hLr,hx,hy,hm,hγ⟩ := exists_short_path_of_intrinsicEDist_lt hd
  have hloc (t : Icc (0 : ℝ) L) :
      ∃ U, IsOpen U ∧ γ t ∈ U ∧ LipschitzOnWith K f (S ∩ U) := by
    have hsub : Icc (0 : ℝ) t.val ⊆ Icc 0 L := Icc_subset_Icc_right t.property.2
    have ht := intrinsicEDist_le_of_lipschitzOnWith t.property.1 (hm.mono_left hsub) (hγ.mono hsub)
    rw [hx,NNReal.coe_one,one_mul] at ht
    obtain ⟨U,hU,hf⟩ := hl _ (hm t.property)
      (ht.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (t.property.2.trans_lt hLr)))
    exact ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,
      hf.mono (inter_subset_inter_right _ interior_subset)⟩
  choose U ho hu hf using hloc
  let V := fun t => (Icc (0 : ℝ) L).domRestrict γ ⁻¹' U t
  have hV (t) : IsOpen (V t) :=
    (ho t).preimage (continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn)
  obtain ⟨t,ht₀,hmon,⟨N,hN⟩,hcov⟩ := exists_monotone_Icc_subset_open_cover_Icc hL hV
    (fun z _ => mem_iUnion.mpr ⟨z,hu z⟩)
  have hdist (j : ℕ) : dist (f x) (f (γ (t j))) ≤ (K : ℝ) * (t j : ℝ) := by
    induction j with
    | zero => rw [ht₀,hx,dist_self,mul_zero]
    | succ j ih =>
      obtain ⟨w,hw⟩ := hcov j
      have hle := hmon (Nat.le_succ j)
      have hstep := (hf w).dist_le_mul _
        (show γ (t j) ∈ S ∩ U w from ⟨hm (t j).property,hw (left_mem_Icc.mpr hle)⟩) _
        (show γ (t (j+1)) ∈ S ∩ U w from
          ⟨hm (t (j+1)).property,hw (right_mem_Icc.mpr hle)⟩)
      have hlen := hγ.dist_le_mul _ (t j).property _ (t (j+1)).property
      change (t j : ℝ) ≤ t (j+1) at hle
      rw [NNReal.coe_one,one_mul,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hle),neg_sub] at hlen
      refine (dist_triangle _ (f (γ (t j))) _).trans ((add_le_add ih
        (hstep.trans (mul_le_mul_of_nonneg_left hlen K.coe_nonneg))).trans_eq ?_)
      rw [← mul_add,add_comm,sub_add_cancel]
  have h := hdist N
  rw [hN N le_rfl,hy] at h
  exact h.trans (mul_le_mul_of_nonneg_left hLr.le K.coe_nonneg)

end RemovableSingularityLean.Weights
