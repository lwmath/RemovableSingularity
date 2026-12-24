/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarEvolution
public import RemovableSingularityLean.Foundations.Integrand
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Metric of the angular variation through chart changes

§4. The three inner products of a Jacobi field and its
covariant derivative obey a closed linear system. Compare with the
scalar solution without choosing a transverse direction along the ray.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology LocalGeometry
open scoped NNReal RealInnerProductSpace

local notation "Tr" => ℝ × ℝ × ℝ

private noncomputable def gramSystem (k : ℝ) : Tr →L[ℝ] Tr :=
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let bc := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let b := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp bc
  let c := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp bc
  ((2 : ℝ) • b).prod ((c - k • a).prod ((-2 * k) • b))

private theorem gramSystem_apply (k : ℝ) (x : Tr) :
    gramSystem k x = (2 * x.2.1, x.2.2 - k * x.1, -2 * k * x.2.1) := rfl

theorem mass_angular_gram {T : ℝ} {k j d : ℝ → ℝ} {X Y : ℝ → E3}
    (hT : 0 ≤ T) (hk : ContinuousOn k (Icc 0 T))
    (hj : j 0 = 0) (hd : d 0 = 1)
    (hjac : ∀ t ∈ Icc 0 T, HasDerivAt j (d t) t ∧ HasDerivAt d (-k t * j t) t)
    (hX : X 0 = 0) (hY : ‖Y 0‖ = 1)
    (h : ∀ t ∈ Icc 0 T, ∃ A B, HasDerivAt X A t ∧ HasDerivAt Y B t ∧
      ⟪A, X t⟫ = ⟪Y t, X t⟫ ∧ ⟪A, Y t⟫ = ⟪Y t, Y t⟫ ∧
      ⟪B, X t⟫ = -k t * ⟪X t, X t⟫ ∧ ⟪B, Y t⟫ = -k t * ⟪X t, Y t⟫) :
    ⟪X T, X T⟫ = j T ^ 2 := by
  let F : ℝ → Tr := fun t => (⟪X t, X t⟫, ⟪X t, Y t⟫, ⟪Y t, Y t⟫)
  let G : ℝ → Tr := fun t => (j t ^ 2, j t * d t, d t ^ 2)
  let A := fun t => gramSystem (k t)
  have hc : ContinuousOn A (Icc 0 T) := by
    have hc' : Continuous gramSystem := by
      unfold gramSystem
      dsimp only
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        (continuous_const.prodMk ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
          ((continuous_const.sub (continuous_id.smul continuous_const)).prodMk
            ((continuous_const.mul continuous_id).smul continuous_const))))
    exact hc'.comp_continuousOn hk
  have hf (t) (ht : t ∈ Icc 0 T) : HasDerivAt F (A t (F t)) t := by
    obtain ⟨a,b,ha,hb,h₁,h₂,h₃,h₄⟩ := h t ht
    refine ((ha.inner ℝ ha).prodMk ((ha.inner ℝ hb).prodMk
      (hb.inner ℝ hb))).congr_deriv ?_
    simp only [A, F, gramSystem_apply]
    rw [real_inner_comm a (X t), real_inner_comm b (X t), real_inner_comm b (Y t),
      h₁, h₂, h₃, h₄, real_inner_comm (X t) (Y t)]
    ext <;> simp <;> ring
  have hg (t) (ht : t ∈ Icc 0 T) : HasDerivAt G (A t (G t)) t := by
    obtain ⟨h₁,h₂⟩ := hjac t ht
    refine ((h₁.pow 2).prodMk ((h₁.mul h₂).prodMk (h₂.pow 2))).congr_deriv ?_
    simp only [A, G, gramSystem_apply]
    ext <;> simp <;> ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let K : ℝ≥0 := ⟨C, (norm_nonneg _).trans (hC 0 (left_mem_Icc.mpr hT))⟩
  have he : EqOn F G (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun t => A t)
      (s := fun _ => univ) (K := K) ?_
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (by simp [F, G, hX, hY, hj, hd])
    intro t ht
    have hb : ‖A t‖₊ ≤ K := hC t (Ico_subset_Icc_self ht)
    exact ((A t).lipschitzWith.weaken hb).lipschitzOnWith
  exact congrArg Prod.fst (he (right_mem_Icc.mpr hT))

end RemovableSingularityLean.OneSidedCurvature
