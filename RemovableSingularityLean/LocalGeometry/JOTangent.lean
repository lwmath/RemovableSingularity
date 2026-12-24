/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOFrame
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Shape in arbitrary immersion coordinates

§2. The normal derivative is tangent and the second
fundamental form is symmetric already for a C² parametrization and
a differentiable unit normal.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

open Submodule
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₂" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {X N : Plane → E3} {p : Plane} {n : E3}

theorem jo_patch_frame (hn : ‖n‖ = 1) :
    ∃ f : Fin 2 → E3, Orthonormal ℝ f ∧ ∀ i, ⟪n, f i⟫ = 0 := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let b : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ n)ᗮ := OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  exact ⟨fun i => (b i : E3), b.orthonormal.comp_linearIsometry ((ℝ ∙ n)ᗮ).subtypeₗᵢ,
    fun i => mem_orthogonal_singleton_iff_inner_right.mp (b i).property⟩

theorem jo_patch_range (hn : ‖n‖ = 1) {T : Plane →L[ℝ] E3}
    (hi : Function.Injective T) (ht : ∀ v, ⟪n, T v⟫ = 0) (v : E3) :
    ⟪n, v⟫ = 0 ↔ ∃ w, T w = v := by
  have hr : T.range = (ℝ ∙ n)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact mem_orthogonal_singleton_iff_inner_right.mpr (ht w)
    · let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
      have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
      exact (LinearMap.finrank_range_of_inj (f := T.toLinearMap) hi).trans
        (finrank_euclideanSpace_fin.trans (finrank_orthogonal_span_singleton hn').symm)
  rw [← mem_orthogonal_singleton_iff_inner_right, ← hr]
  rfl

theorem jo_normal_tangent (hN : DifferentiableAt ℝ N p)
    (hn : ∀ᶠ y in 𝓝 p, ‖N y‖ = 1) (v : Plane) :
    ⟪N p, D N p v⟫ = 0 := by
  have hd := hN.hasFDerivAt.inner ℝ hN.hasFDerivAt
  have he : (fun y => ⟪N y, N y⟫) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    filter_upwards [hn] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h := DFunLike.congr_fun
    (hd.unique ((hasFDerivAt_const (1 : ℝ) p).congr_of_eventuallyEq he)) v
  change ⟪N p, D N p v⟫ + ⟪D N p v, N p⟫ = 0 at h
  rw [real_inner_comm (N p)] at h
  linarith

theorem jo_shape_entry (hc : ContDiffAt ℝ 2 X p) (hN : DifferentiableAt ℝ N p)
    (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, D X y v⟫ = 0) (v w : Plane) :
    ⟪D N p v, D X p w⟫ = -⟪N p, D (D X) p v w⟫ := by
  have hd := (hc.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hf := hN.hasFDerivAt.inner ℝ (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p))
  have he : (fun y => ⟪N y, D X y w⟫) =ᶠ[𝓝 p] fun _ => 0 :=
    ht.mono fun _ hy => hy w
  have h := DFunLike.congr_fun
    (hf.unique ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq he)) v
  change ⟪N p, D X p 0 + D (D X) p v w⟫ + ⟪D N p v, D X p w⟫ = 0 at h
  rw [map_zero, zero_add] at h
  linarith

theorem jo_patch_symm (hc : ContDiffAt ℝ 2 X p) (hN : DifferentiableAt ℝ N p)
    (ht : ∀ᶠ y in 𝓝 p, ∀ v, ⟪N y, D X y v⟫ = 0) (v w : Plane) :
    ⟪D N p v, D X p w⟫ = ⟪D N p w, D X p v⟫ := by
  rw [jo_shape_entry hc hN ht, jo_shape_entry hc hN ht, hc.isSymmSndFDerivAt (by norm_num) v w]

end RemovableSingularityLean.LocalGeometry
