/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAtoms
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Transversality of the line to a wall graph

§6. Differentiating the defining equation on the graph kills
the two graph directions. If the vertical derivative also vanished,
the full differential would be zero.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Metric OneSidedCurvature
open scoped Topology RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem band_transverse {S : Set E3} {x e : E3} {a : ℝ} {i : Plane →ₗᵢ[ℝ] E3}
    {v : Plane → ℝ} (ha : 0 < a) (hi : ∀ w, ⟪e, w⟫ = 0 ↔ ∃ z, i z = w)
    (hv : tubeWallUnit S x e a i v) (he : ‖e‖ = 1) {y : E3} (hy : x + (a * v 0) • e = y)
    {f : E3 → ℝ} (hf : defines_surface_at 2 f S y) :
    fderiv ℝ f y e ≠ 0 := by
  let g := fun z => x + a • (i z + v z • e)
  have hg : g 0 = y := by simpa only [g, map_zero, zero_add, smul_smul] using hy
  rw [← hg] at hf ⊢
  have hc : ContDiffAt ℝ 2 f (g 0) := contMDiffAt_iff_contDiffAt.mp hf.1
  have h0 : (0 : Plane) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hd := ((i.toContinuousLinearMap.hasFDerivAt.add
    (((hv.1 0 h0).differentiableAt (by decide)).hasFDerivAt.smul_const e)).const_smul a).const_add x
  have hz : (f ∘ g) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd.continuousAt.eventually hf.2.2] with z hZ h
    exact h.mp (hv.2.2 z hZ).1
  have hzero := ((hc.differentiableAt (by decide)).hasFDerivAt.comp 0 hd).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : Plane)).congr_of_eventuallyEq hz)
  intro h
  apply hf.2.1
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ f (g 0) = (0 : E3 →L[ℝ] ℝ)
  ext w
  have ho : ⟪e, w - ⟪e, w⟫ • e⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one, sub_self]
  obtain ⟨p, hp⟩ := (hi _).mp ho
  have hker : fderiv ℝ f (g 0) (a • (i p + fderiv ℝ v 0 p • e)) = 0 :=
    DFunLike.congr_fun hzero p
  simp only [hp, map_smul, map_add, map_sub, h, smul_eq_mul, mul_zero, sub_zero, add_zero] at hker
  exact (mul_eq_zero.mp hker).resolve_left ha.ne'

end RemovableSingularityLean.Weights
