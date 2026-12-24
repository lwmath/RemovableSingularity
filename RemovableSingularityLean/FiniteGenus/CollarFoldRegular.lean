/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.CollarSeam
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum

/-!
# Regular equations for the folded collar

§3. In the product of the ambient space with the signed
collar coordinate, impose the surface equation and g + min(a,0)² = 0.
The latter equation joins the base to the vertical strip with a
continuous differential. Below the seam the vertical derivative gives
transversality. At and above the seam the outward conormal does so.
-/

public section

namespace RemovableSingularityLean.FiniteGenus

open Set Filter Topology

/-- Outward change of the level g per unit increase in the signed
collar coordinate. It vanishes on the vertical part. -/
@[expose] noncomputable def foldSpeed (a : ℝ) : ℝ := -2 * min a 0

theorem continuous_foldSpeed : Continuous foldSpeed :=
  continuous_const.mul (continuous_id.min continuous_const)

theorem foldSpeed_nonneg (a : ℝ) : 0 ≤ foldSpeed a :=
  mul_nonneg_of_nonpos_of_nonpos (by norm_num) (min_le_right _ _)

theorem foldSpeed_pos_iff {a : ℝ} : 0 < foldSpeed a ↔ a < 0 := by
  rw [foldSpeed, neg_mul, neg_pos, ← lt_div_iff₀' zero_lt_two, zero_div, min_lt_iff]
  exact or_iff_left (lt_irrefl _)

/-- Both one-sided derivatives of the folding term vanish at the seam. -/
theorem fold_square_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t : ℝ => (min t 0) ^ 2) (-foldSpeed a) a := by
  let q := fun t : ℝ => (min t 0) ^ 2
  have hl (h : a ≤ 0) : HasDerivWithinAt q (-foldSpeed a) (Iic 0) a := by
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_id' a).fun_pow 2
    rw [foldSpeed, min_eq_left h, neg_mul, neg_neg]
    refine hd.hasDerivWithinAt.congr_of_mem ?_ h
    intro t ht
    simp only [q, min_eq_left (mem_Iic.mp ht)]
  have hr (h : 0 ≤ a) : HasDerivWithinAt q (-foldSpeed a) (Ici 0) a := by
    rw [foldSpeed, min_eq_right h, mul_zero, neg_zero]
    refine (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ h
    intro t ht
    simp only [q, min_eq_right (mem_Ici.mp ht), sq, mul_zero]
  rcases lt_trichotomy a 0 with h | h | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl h.le).union (hr h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

theorem fold_square_contDiff : ContDiff ℝ 1 (fun t : ℝ => (min t 0) ^ 2) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun a => (fold_square_hasDerivAt a).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ => (min t 0) ^ 2) = fun a => -foldSpeed a from
    funext fun a => (fold_square_hasDerivAt a).deriv]
  exact continuous_foldSpeed.neg

/-- Full rank of the two defining equations and the resulting formula
for testing tangency, including at the seam. -/
theorem folded_graph_regular {S : Set E3} {g f : E3 → ℝ} {z : E3 × ℝ}
    (hs : embedded_surface S) (hx : z.1 ∈ S) (hf : defines_surface_at 2 f S z.1)
    (hg : ContDiffAt ℝ 1 g z.1)
    (hn : z.2 < 0 ∨ surfaceProjection hs z.1 (gradient g z.1) ≠ 0) :
    let H := fun y : E3 × ℝ => (f y.1, g y.1 + (min y.2 0) ^ 2)
    ContDiffAt ℝ 1 H z ∧ Function.Surjective (fderiv ℝ H z) ∧
      ∀ v, fderiv ℝ H z v =
        (fderiv ℝ f z.1 v.1, fderiv ℝ g z.1 v.1 - foldSpeed z.2 * v.2) := by
  intro H
  have hc : ContDiffAt ℝ 1 f z.1 :=
    (show ContDiffAt ℝ 2 f z.1 from contMDiffAt_iff_contDiffAt.mp hf.1).of_le (by norm_num)
  constructor
  · exact (hc.comp z (f := Prod.fst) contDiffAt_fst).prodMk
      ((hg.comp z (f := Prod.fst) contDiffAt_fst).add
        (fold_square_contDiff.contDiffAt.comp z (f := Prod.snd) contDiffAt_snd))
  let L := (fderiv ℝ f z.1).comp (ContinuousLinearMap.fst ℝ E3 ℝ)
  let M := (fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ E3 ℝ) +
    (-foldSpeed z.2) • (ContinuousLinearMap.snd ℝ E3 ℝ)
  obtain ⟨hdf, hf'⟩ := strict_surface_equation hf
  have hH : HasFDerivAt H (L.prod M) z :=
    (hdf.hasFDerivAt.comp z (f := Prod.fst) hasFDerivAt_fst).prodMk
      (((hg.differentiableAt one_ne_zero).hasFDerivAt.comp z
        (f := Prod.fst) hasFDerivAt_fst).add
        ((fold_square_hasDerivAt z.2).comp_hasFDerivAt z (f := Prod.snd) hasFDerivAt_snd))
  have hL : L ≠ 0 := by
    intro he
    exact hf' (ContinuousLinearMap.ext fun v => DFunLike.congr_fun he (v, 0))
  have hM (v : E3 × ℝ) : M v = fderiv ℝ g z.1 v.1 - foldSpeed z.2 * v.2 := by
    rw [sub_eq_add_neg, ← neg_mul]
    rfl
  rw [hH.fderiv]
  refine ⟨?_, fun v => Prod.ext rfl (hM v)⟩
  rcases hn with ha | hn
  · refine transverse_coordinates hL (v := (0, 1)) (map_zero (fderiv ℝ f z.1)) ?_
    rw [hM, map_zero, zero_sub, mul_one]
    exact neg_ne_zero.mpr (foldSpeed_pos_iff.mpr ha).ne'
  · obtain ⟨_, ht, hp, _⟩ := outerNormal_outward hs hx hf hn
    refine transverse_coordinates hL (v := (outerNormal hs g z.1, 0)) ht ?_
    rw [hM, mul_zero, sub_zero]
    exact hp.ne'

end RemovableSingularityLean.FiniteGenus
