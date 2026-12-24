/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import RemovableSingularityLean.LocalGeometry.GraphTransport
import RemovableSingularityLean.LocalGeometry.SmoothSpatial

/-!
# Smooth dependence of autonomous flows on time and initial data

§2. The approximating smooth vector fields have smooth flows.
To gain one derivative, solve the linear variation equation with arbitrary
initial frame and apply the previous order of regularity to the enlarged
system. This works on every compact subinterval about zero.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → E} {U : Set E} {T : ℝ} {Φ : ℝ → E → E}

omit [NormedSpace ℝ E] in
/-- A spatial estimate uniform in time upgrades continuity of one trajectory
to joint continuity at an interior time. -/
private theorem continuousAt_ode_of_bound {x : E} {t C : ℝ}
    (ht : t ∈ Ioo (-T) T) (hc : ContinuousAt (fun s => Φ s x) t)
    (hb : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (-T) T, ‖Φ s y - Φ s x‖ ≤ C * ‖y - x‖) :
    ContinuousAt (Function.uncurry Φ) (t, x) := by
  have hfst : Tendsto Prod.fst (𝓝 (t, x)) (𝓝 t) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  have h : Tendsto (fun q : ℝ × E => Φ q.1 q.2 - Φ q.1 x) (𝓝 (t, x)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun q : ℝ × E => C * ‖q.2 - x‖) ?_ ?_)
    · filter_upwards [hfst.eventually (Icc_mem_nhds ht.1 ht.2), hsnd.eventually hb]
        with q hq hq' using hq' _ hq
    · simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hsnd).const_mul C
  change Tendsto (fun q : ℝ × E => Φ q.1 q.2) (𝓝 (t, x)) (𝓝 (Φ t x))
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using h.add (hc.tendsto.comp hfst)

/-- Combine the time and space partials into the full differential on an open cylinder. -/
private theorem contDiffOn_ode_succ {n : ℕ} {D : ℝ → E → E →L[ℝ] E}
    (ho : IsOpen U) (hV : ContDiff ℝ n V)
    (hz : ∀ x ∈ U, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t)
    (hc : ContDiffOn ℝ n (Function.uncurry Φ) (Ioo (-T) T ×ˢ U))
    (hx : ∀ t ∈ Ioo (-T) T, ∀ x ∈ U, HasFDerivAt (Φ t) (D t x) x)
    (hD : ContDiffOn ℝ n (Function.uncurry D) (Ioo (-T) T ×ˢ U)) :
    ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry Φ) (Ioo (-T) T ×ˢ U) := by
  let S := Ioo (-T) T ×ˢ U
  have hs : IsOpen S := isOpen_Ioo.prod ho
  let L := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (V (Φ t x))
  have hL : ContDiffOn ℝ n (Function.uncurry L) S :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.comp_contDiffOn
      (hV.comp_contDiffOn hc)
  let J := fun p : ℝ × E => (L p.1 p.2).coprod (D p.1 p.2)
  have hJ : ContDiffOn ℝ n J S :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := E) (G := E) ℝ).contDiff.comp_contDiffOn
      (hL.prodMk hD)
  rw [Nat.cast_add, Nat.cast_one]
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn).mpr
    ⟨by simp, J, hJ, ?_⟩
  intro p hp
  have hu := hs.eventually_mem hp
  exact (hasStrictFDerivAt_uncurry_coprod (f := Φ) (f₁ := L) (f₂ := D)
    (hu.mono fun q hq => (hz _ hq.2 _ hq.1).hasFDerivAt)
    (hu.mono fun q hq => hx _ hq.1 _ hq.2)
    (hL.continuousOn.continuousAt (hs.mem_nhds hp))
    (hD.continuousOn.continuousAt (hs.mem_nhds hp))).hasFDerivAt.hasFDerivWithinAt

/-- Solve the variation equation for arbitrary initial frame on the same
compact interval as the original trajectory. -/
private theorem exists_ode_variation [CompleteSpace E]
    (hT : 0 ≤ T) (hV : ContDiff ℝ ∞ V)
    (hz : ∀ x ∈ U, IsIntegralCurveOn (fun s => Φ s x) (fun _ => V) (Icc (-T) T)) :
    ∃ P : E × (E →L[ℝ] E) → ℝ → E →L[ℝ] E,
      ∀ p : E × (E →L[ℝ] E), p.1 ∈ U → P p 0 = p.2 ∧
        ∀ t ∈ Icc (-T) T, HasDerivAt (P p) ((fderiv ℝ V (Φ t p.1)).comp (P p t)) t := by
  have h (p : E × (E →L[ℝ] E)) (hp : p.1 ∈ U) :=
    exists_graph_transport hT
      ((hV.continuous_fderiv (by simp)).comp_continuousOn (hz _ hp).continuousOn) p.2
  choose! P hi hd using h
  exact ⟨P, fun p hp => ⟨hi p hp, hd p hp⟩⟩

/-- Every solution family of a smooth autonomous vector field on a common
open time interval depends smoothly on both time and initial data. -/
theorem contDiffOn_ode_flow [CompleteSpace E]
    (hT : 0 < T) (ho : IsOpen U) (hV : ContDiff ℝ ∞ V)
    (h0 : ∀ x ∈ U, Φ 0 x = x)
    (hz : ∀ x ∈ U, ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) :
    ContDiffOn ℝ ∞ (Function.uncurry Φ) (Ioo (-T) T ×ˢ U) := by
  rw [contDiffOn_infty]
  intro n
  -- Induct over all phase spaces so we can enlarge the system by a linear map.
  induction n generalizing E T with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨r, hr, hrT⟩ := exists_between (max_lt hT (abs_lt.mpr ht))
    have hsub : Icc (-r) r ⊆ Ioo (-T) T := Icc_subset_Ioo (neg_lt_neg hrT) hrT
    obtain ⟨C, _, hb⟩ := exists_eventually_norm_sub_ode_le (max_lt_iff.mp hr).1.le ho hx hV h0
      (fun y hy s hs => (hz y hy s (hsub hs)).hasDerivWithinAt)
    exact (continuousAt_ode_of_bound (abs_lt.mp (max_lt_iff.mp hr).2)
      (hz x hx t ht).continuousAt hb).continuousWithinAt
  | succ n ih =>
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨r, hr, hrT⟩ := exists_between (max_lt hT (abs_lt.mpr ht))
    have hr0 := (max_lt_iff.mp hr).1
    have hsub : Icc (-r) r ⊆ Ioo (-T) T := Icc_subset_Ioo (neg_lt_neg hrT) hrT
    have hz' (y : E) (hy : y ∈ U) :
        IsIntegralCurveOn (fun s => Φ s y) (fun _ => V) (Icc (-r) r) :=
      fun s hs => (hz y hy s (hsub hs)).hasDerivWithinAt
    obtain ⟨P, hP⟩ := exists_ode_variation hr0.le hV hz'
    let W := fun p : E × (E →L[ℝ] E) => (V p.1, (fderiv ℝ V p.1).comp p.2)
    let Ψ := fun s (p : E × (E →L[ℝ] E)) => (Φ s p.1, P p s)
    have hW : ContDiff ℝ ∞ W :=
      (hV.comp contDiff_fst).prodMk
        (((contDiff_infty_iff_fderiv.mp hV).2.comp contDiff_fst).clm_comp contDiff_snd)
    have hΨ : ContDiffOn ℝ n (Function.uncurry Ψ) (Ioo (-r) r ×ˢ (U ×ˢ univ)) :=
      ih hr0 (ho.prod isOpen_univ) hW (fun p hp => Prod.ext (h0 _ hp.1) (hP p hp.1).1)
        (fun p hp s hs => (hz _ hp.1 s (hsub (Ioo_subset_Icc_self hs))).prodMk
          ((hP p hp.1).2 s (Ioo_subset_Icc_self hs)))
    let I := ContinuousLinearMap.id ℝ E
    let D := fun s y => P (y, I) s
    have hp : ContDiffOn ℝ n (fun q : ℝ × E => (Φ q.1 q.2, D q.1 q.2)) (Ioo (-r) r ×ˢ U) :=
      hΨ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := I)))).contDiffOn
        (fun _ hq => ⟨hq.1, hq.2, mem_univ _⟩)
    have hd (s : ℝ) (hs : s ∈ Ioo (-r) r) (y : E) (hy : y ∈ U) :
        HasFDerivAt (Φ s) (D s y) y := by
      refine hasFDerivAt_ode_of_variation hr0.le ho hy hV h0 hz'
        (hP (y, I) hy).1 ?_ (Ioo_subset_Icc_self hs)
      intro w u hu
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        (((hP (y, I) hy).2 u hu).clm_apply (hasDerivAt_const u w)).hasDerivWithinAt
          (s := Icc (-r) r)
    have h := contDiffOn_ode_succ ho (contDiff_infty.mp hV n)
      (fun y hy s hs => hz y hy s (hsub (Ioo_subset_Icc_self hs))) hp.fst hd hp.snd
    exact (h.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds
      (show (t, x) ∈ Ioo (-r) r ×ˢ U from ⟨abs_lt.mp (max_lt_iff.mp hr).2, hx⟩))).contDiffWithinAt

end RemovableSingularityLean.LocalGeometry
