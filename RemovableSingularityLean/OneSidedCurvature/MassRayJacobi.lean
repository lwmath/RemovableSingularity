/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarFrame
import RemovableSingularityLean.LocalGeometry.GraphJacobi
import Mathlib.Tactic.Linarith

/-!
# Scalar Jacobi fields up to the open end of a fan

§4. Pick a single signed solution for each direction,
without extending the curvature to the endpoint at twice the cell scale.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry

theorem mass_ray_jacobi {T : ℝ} {k : ℝ → ℝ} (hT : 0 < T)
    (hk : ContinuousOn k (Ico 0 T)) :
    ∃ j d : ℝ → ℝ, j 0 = 0 ∧ d 0 = 1 ∧ ∀ t ∈ Ico 0 T,
      HasDerivAt j (d t) t ∧ HasDerivAt d (-k t * j t) t := by
  let A := fun s => graphJacobiBlock (k |s| • ContinuousLinearMap.id ℝ ℝ)
  have hc (b : Ioo (0 : ℝ) T) : ContinuousOn A (Icc (-b.val) b.val) := by
    apply continuous_graphJacobiBlock.comp_continuousOn
    exact (hk.comp continuous_abs.continuousOn
      (fun t ht => ⟨abs_nonneg _, (abs_le.mpr ht).trans_lt b.property.2⟩)).smul continuousOn_const
  choose f hf hd using fun b : Ioo (0 : ℝ) T =>
    exists_linear_solution_on_Icc b.property.1.le (hc b) (0,1)
  have agree (a b : Ioo (0 : ℝ) T) (s : ℝ) (ha : |s| ≤ a.val) (hb : |s| ≤ b.val) :
      f a s = f b s := by
    let r : Ioo (0 : ℝ) T :=
      ⟨min a.val b.val, lt_min a.property.1 b.property.1, (min_le_left _ _).trans_lt a.property.2⟩
    exact eqOn_linear_solution_Icc r.property.1 (hc r)
      (f := f a) (g := f b)
      (fun t ht => (hd a t (abs_le.mp ((abs_le.mpr ht).trans (min_le_left _ _)))).hasDerivWithinAt)
      (fun t ht => (hd b t (abs_le.mp ((abs_le.mpr ht).trans (min_le_right _ _)))).hasDerivWithinAt)
      ((hf a).trans (hf b).symm) (abs_le.mp (le_min ha hb))
  let b : ℝ → Ioo (0 : ℝ) T := fun s => if hs : |s| < T then
      ⟨(|s| + T) / 2, by constructor <;> linarith [abs_nonneg s]⟩
    else ⟨T / 2, half_pos hT, half_lt_self hT⟩
  have hb (s : ℝ) (hs : |s| < T) : |s| < (b s).val := by
    simp only [b, dite_eq_left hs]
    linarith
  let F := fun t => f (b t) t
  refine ⟨fun t => (F t).1, fun t => (F t).2, congrArg Prod.fst (hf (b 0)),
    congrArg Prod.snd (hf (b 0)), ?_⟩
  intro t ht
  have h := hb t (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hF : HasDerivAt F (A t (F t)) t := by
    refine (hd (b t) t (abs_le.mp h.le)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with s hs
    exact agree (b s) (b t) s (hb s (lt_trans hs (b t).property.2)).le (le_of_lt hs)
  refine ⟨hF.fst, ?_⟩
  rw [neg_mul]
  have hs : HasDerivAt (fun s => (F s).2) (-(k |t| * (F t).1)) t := hF.snd
  rwa [abs_of_nonneg ht.1] at hs

end RemovableSingularityLean.OneSidedCurvature
