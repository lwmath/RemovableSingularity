/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRayCharge
public import RemovableSingularityLean.OneSidedCurvature.TubeRayDrop
import RemovableSingularityLean.OneSidedCurvature.TubeLastCrossing
import RemovableSingularityLean.OneSidedCurvature.TubeRayStay
import RemovableSingularityLean.OneSidedCurvature.MassJacobi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Jacobi slope along a low-ending minimizing ray

§4. If the Jacobi factor grows rapidly, use the
quarter-maximum interval. A ray staying low there pays through the
curvature term. Otherwise charge only the part after the last
crossing of height 4t, where the endpoint forces a height drop.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open scoped ENNReal
local notation "E" => ENNReal.ofReal

theorem tube_ray_slope {H g j f d K : ℝ → ℝ} {w : ℝ → ℝ≥0∞} {I : Set ℝ}
    {s t R η C : ℝ} (ht : 0 < t) (hR : 2 ≤ R)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1)
    (hs : 0 < s) (hsR : s ≤ R * t) (hi : Ioc 0 s ⊆ I) (hH : H s < 2 * t)
    (hC : 0 ≤ C) (hshort : C * s ^ 2 ≤ 1 / 8) (hj : j 0 = 0) (hd : d 0 = 1)
    (hj' : ∀ u ∈ Icc 0 s, HasDerivAt j (d u) u)
    (hd' : ∀ u ∈ Icc 0 s, HasDerivAt d (-K u * j u) u)
    (hk : ContinuousOn K (Icc 0 s)) (hk' : ∀ u ∈ Icc 0 s, K u ≤ C)
    (hg : ContinuousOn g (Icc 0 s)) (hf : ContinuousOn f (Icc 0 s))
    (hder : ∀ u ∈ Icc 0 s, HasDerivAt H (g u) u)
    (hb : ∀ u ∈ Icc 0 s, f u ∈ Icc (0 : ℝ) 1 ∧ -g u ≤ 2 * f u)
    (hw : ∀ u ∈ Ioc 0 s, H u < 4 * t →
      E ((-K u - C) * j u) ≤ w u ∧ E (f u ^ (2 + η) / t ^ 2 * j u) ≤ w u)
    (hbig : 4 * s < j s) :
    ∃ L : ℝ, 0 < L ∧ j s ≤ L * s ∧
      E L ≤ E (2 + 512 * Real.exp 1 * (1 + Real.log R)) * ∫⁻ u in I, w u := by
  obtain ⟨L,a,b,hL,ha,hab,hbs,hdb,hda,hjL,hderiv⟩ :=
    mass_jacobi_crossing hj hd hj' hd' hC hk' hshort ⟨hs,le_rfl⟩ hbig
  have hl : 0 < L := by linarith
  refine ⟨L,hl,hjL s ⟨hs.le,le_rfl⟩,?_⟩
  have hcj : ContinuousOn j (Icc 0 s) := fun u hu => (hj' u hu).continuousAt.continuousWithinAt
  have hch : ContinuousOn H (Icc 0 s) := fun u hu => (hder u hu).continuousAt.continuousWithinAt
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have he := hη.1
  by_cases hx : ∀ u ∈ Icc a b, H u < 4 * t
  · have hsub := Icc_subset_Icc ha.le hbs
    have hu := tube_ray_stay ha.le hab.le hbs hl hC (by linarith only [hshort]) hda hdb
      (fun u hu => hd' u (hsub hu)) (hk.mono hsub) (hcj.mono hsub)
      (fun u hu => hjL u (hsub hu))
    have hq : ContinuousOn (fun u => (-K u - C) * j u) (Icc a b) :=
      (((hk.neg.sub (continuousOn_const (c := C))).mul hcj).mono hsub)
    refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (show
      (2 : ℝ) ≤ 2 + 512 * Real.exp 1 * (1 + Real.log R) from
        le_add_of_nonneg_right (by positivity))) _)
    refine tube_ray_charge ((Ioc_subset_Ioc ha.le hbs).trans hi) zero_le_two
      (hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (by linarith only [hu]) ?_
    exact fun u hu => (hw u (Ioc_subset_Ioc ha.le hbs hu) (hx u (Ioc_subset_Icc_self hu))).1
  push Not at hx
  obtain ⟨u,hu,hu'⟩ := hx
  have has := hab.le.trans hbs
  have hsub := Icc_subset_Icc ha.le (le_refl s)
  have hlip (x) (hx : x ∈ Icc a s) (y) (hy : y ∈ Icc a s) (hxy : x ≤ y) :
      H x - H y ≤ 2 * (y - x) := by
    rcases hxy.eq_or_lt with rfl | hxy
    · simp
    have hxy' := Icc_subset_Icc (ha.le.trans hx.1) hy.2
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope H g hxy (hch.mono hxy')
      (fun z hz => hder z (hxy' (Ioo_subset_Icc_self hz)))
    obtain ⟨hfn,hgn⟩ := hb z (hxy' (Ioo_subset_Icc_self hz))
    have hz₀ : -g z ≤ 2 := by linarith only [hgn,hfn.2]
    have heq : g z * (y - x) = H y - H x := (eq_div_iff (sub_pos.mpr hxy).ne').mp hz'
    linarith only [heq,mul_le_mul_of_nonneg_right hz₀ (sub_nonneg.mpr hxy.le)]
  obtain ⟨v,hv,_,hv',hv₃,hv₄⟩ := tube_last_crossing ht has (hch.mono hsub) hlip hH
    ⟨u,⟨hu.1,hu.2.trans hbs⟩,hu'⟩
  have hav : a ≤ v + t / 2 := hv.1.trans (le_add_of_nonneg_right (by positivity))
  have hva := ha.le.trans hav
  have hsub' := Icc_subset_Icc hva (le_refl s)
  have hcost := tube_ray_drop ht hR hv' ((sub_le_self s (ha.le.trans hv.1)).trans hsR)
    hη hsmall hl (by linarith only [hv₃,hH] : t ≤ H (v + t / 2) - H s)
    (hg.mono hsub') (hf.mono hsub') (hcj.mono hsub')
    (fun u hu => hder u (hsub' hu)) (by
      intro y hy
      obtain ⟨hfy,hgy⟩ := hb y (hsub' hy)
      refine ⟨hfy.1,hgy,?_⟩
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hv.1 _) hl.le) (by positivity)).trans
        (hderiv y ⟨hav.trans hy.1,hy.2⟩).2)
  have hq : IntegrableOn (fun u => f u ^ (2 + η) / t ^ 2 * j u) (Ioc (v + t / 2) s) :=
    ((((hf.rpow_const (fun _ _ => Or.inr (by positivity : 0 ≤ 2 + η))).div_const _).mul
      hcj).mono hsub').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (tube_ray_charge ((Ioc_subset_Ioc hva le_rfl).trans hi) (by positivity) hq hcost
    (fun y hy => (hw y (Ioc_subset_Ioc hva le_rfl hy) (hv₄ y (Ioc_subset_Icc_self hy))).2)).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_two)) _)


end RemovableSingularityLean.OneSidedCurvature
