/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxUnitChord
public import RemovableSingularityLean.IntrinsicFlux.FluxMinSegment

/-!
# Chord length on a compactly contained intrinsic ball

Compare a minimizing unit geodesic with its initial velocity.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature

local notation "E" => ENNReal.ofReal

theorem flux_min_chord {S : Set E3} {p q : E3} {R t C : ℝ} (hs : embedded_surface S)
    (hp : p ∈ S) (hq : q ∈ S) (hc : 0 ≤ C) (ht : 0 ≤ t) (hlt : t < R)
    (he : intrinsicEDist S p q = E t)
    (hk : IsCompact (closure {y ∈ S | intrinsicEDist S p y < E R}))
    (hks : closure {y ∈ S | intrinsicEDist S p y < E R} ⊆ S)
    (hA : ∀ y ∈ S, intrinsicEDist S p y ≤ E R → gapBaseCurvature S y ≤ C) :
    t ≤ dist p q + C*t^2 := by
  obtain ⟨β,V,hβ₀,hβt,hseg⟩ := flux_min_segment hs hp hq ht hlt he hk hks
  have hu (s) (h : s ∈ Icc 0 t) := (hseg s h).1
  have hb (s) (h : s ∈ Icc 0 t) : gapBaseCurvature S (β s) ≤ C :=
    hA _ (hu _ h).1 ((hseg s h).2.1.trans_le (ENNReal.ofReal_le_ofReal (h.2.trans hlt.le)))
  have hz := left_mem_Icc.mpr ht
  have h := flux_flow_chord hs hc hz hu hb
  rw [hβ₀,hβt,sub_zero,norm_sub_rev] at h
  have hh := (norm_sub_norm_le _ _).trans h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,(hu _ hz).2.1,mul_one,
    ← dist_eq_norm,dist_comm] at hh
  exact sub_le_iff_le_add'.mp hh

end RemovableSingularityLean.IntrinsicFlux
