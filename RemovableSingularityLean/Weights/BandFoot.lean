/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallInterior
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Disk coordinates of a map into a graph

§6. Projection onto the plane annihilates the vertical component.
Rescaling to the unit disk costs the reciprocal of the graph radius.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Topology Metric OneSidedCurvature
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem band_foot {S : Set E3} {p : E3 → E3} {x e : E3} {b : ℝ}
    {j : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ}
    (hb : 0 < b) (hj : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, j z = w)
    (hu : tubeWallUnit S x e b j u) (hu0 : u 0 = 0) (hpx : p x = x)
    (hm : ∀ᶠ z in 𝓝 x, p z ∈ S) (hp : DifferentiableAt ℝ p x)
    (hd : ‖fderiv ℝ p x‖ ≤ 1) :
    ∃ q : E3 → Plane, q x = 0 ∧ DifferentiableAt ℝ q x ∧ ‖fderiv ℝ q x‖ ≤ b⁻¹ ∧
      ∀ᶠ z in 𝓝 x, p z = x + b • (j (q z) + u (q z) • e) := by
  let P := j.toContinuousLinearMap.adjoint
  let q := fun z => b⁻¹ • P (p z - x)
  have hq : HasFDerivAt q (b⁻¹ • P.comp (fderiv ℝ p x)) x :=
    (P.hasFDerivAt.comp x (hp.hasFDerivAt.sub_const x)).const_smul b⁻¹
  refine ⟨q,by simp [q,hpx],hq.differentiableAt,?_,?_⟩
  · have hP : ‖P‖ ≤ 1 := by
      unfold P
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact j.norm_toContinuousLinearMap_le
    rw [hq.fderiv,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le]
    exact mul_le_of_le_one_right (inv_pos.mpr hb).le
      ((P.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans hd))
  let g := fun y => x + b • (j y + u y • e)
  have hopen : g '' ball 0 1 ∈ 𝓝[S] x := by
    have hg : g 0 = x := by simp [g,hu0]
    exact hg ▸ (show g '' ball 0 1 ∈ 𝓝[S] (g 0) from
      (hu.2.2 0 (mem_ball_self zero_lt_one)).2)
  have ht : Tendsto p (𝓝 x) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [hpx] using hp.continuousAt.tendsto,hm⟩
  have hPj (y) : P (j y) = y := DFunLike.congr_fun j.adjoint_comp_self y
  have hPe : P e = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left, ContinuousLinearMap.adjoint_inner_left]
    exact (hj _).mpr ⟨w,rfl⟩
  filter_upwards [ht hopen] with z hz
  obtain ⟨y,_,hy⟩ := hz
  have he : q z = y := by
    unfold q
    rw [← hy]
    simp only [g,add_sub_cancel_left,map_smul,map_add,hPj,hPe,smul_zero,add_zero,
      inv_smul_smul₀ hb.ne']
  rw [he]
  exact hy.symm

end RemovableSingularityLean.Weights
