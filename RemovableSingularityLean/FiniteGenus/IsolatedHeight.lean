/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.NoExtrema
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isolated critical points of an implicit height

§3. At a critical point the derivative of the
moving leaf differential is the Hessian of the fixed leaf. Full rank
isolates the zero without taking two derivatives of the height.
-/

public section

open Set Filter Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem injective_bilinear {H : Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hd : (Matrix.of fun i j => H (b i) (b j)).det ≠ 0) : Function.Injective H := by
  let M := Matrix.of fun i j => H (b i) (b j)
  have hz (v : Plane) (hv : H v = 0) : v = 0 := by
    let c := fun j => b.repr v j
    have hc : M.transpose.mulVec c = 0 := by
      ext i
      have he : H (∑ j, b.repr v j • b j) (b i) = 0 := by
        rw [b.sum_repr, hv, zero_apply]
      simpa only [M, c, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply, mul_comm] using he
    have hd' : M.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hd
    have hz : c = 0 := by
      by_contra h
      exact hd' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, h, hc⟩)
    have hrep : b.repr v = 0 := Finsupp.ext (fun j => congrFun hz j)
    exact b.repr.injective (hrep.trans (map_zero _).symm)
  exact fun v w hvw => sub_eq_zero.mp (hz _ (by rw [map_sub, hvw, sub_self]))

variable {u : Plane → ℝ} {g : ℝ → Plane → ℝ}

/-- The fixed and moving leaf differentials have the same derivative
at a critical point of the height. -/
theorem moving_differential_at_critical (hu : HasFDerivAt u (0 : Plane →L[ℝ] ℝ) 0)
    (hg : DifferentiableAt ℝ (fun p : Plane × ℝ => fderiv ℝ (g p.2) p.1) (0, u 0)) :
    HasFDerivAt (fun y => fderiv ℝ (g (u y)) y)
      (fderiv ℝ (fderiv ℝ (g (u 0))) 0) 0 := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : Plane)
  have hf := hg.hasFDerivAt.comp 0 (hi.prodMk (hasFDerivAt_const (u 0) 0))
  erw [hf.fderiv]
  exact hg.hasFDerivAt.comp 0 (hi.prodMk hu)

private theorem critical_leaf {y : Plane} (hu : HasFDerivAt u (0 : Plane →L[ℝ] ℝ) y)
    (hg : DifferentiableAt ℝ (fun p : Plane × ℝ => g p.2 p.1) (y, u y))
    (hzero : ∀ᶠ z in 𝓝 y, g (u z) z = 0) : fderiv ℝ (g (u y)) y = 0 := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) y
  have hf := hg.hasFDerivAt.comp y (hi.prodMk (hasFDerivAt_const (u y) y))
  erw [hf.fderiv]
  have hm := hg.hasFDerivAt.comp y (hi.prodMk hu)
  exact hm.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hzero)

/-- Local finiteness follows from the C¹ dependence of the spatial
leaf differential, even though the height need only be C¹. -/
theorem isolated_height_critical (hu : ContDiffAt ℝ 1 u 0)
    (hg : ∀ᶠ y in 𝓝 (0 : Plane),
      DifferentiableAt ℝ (fun p : Plane × ℝ => g p.2 p.1) (y, u y))
    (hzero : ∀ᶠ y in 𝓝 (0 : Plane), g (u y) y = 0)
    (hc : DifferentiableAt ℝ (fun p : Plane × ℝ => fderiv ℝ (g p.2) p.1) (0, u 0))
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hd : fderiv ℝ u 0 = 0 →
      (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (g (u 0))) 0 (b i) (b j)).det ≠ 0) :
    ∀ᶠ y in 𝓝 (0 : Plane), fderiv ℝ u y = 0 → y = 0 := by
  by_cases h : fderiv ℝ u 0 = 0
  · have hh := (hu.differentiableAt one_ne_zero).hasFDerivAt
    rw [h] at hh
    have hinj := injective_bilinear b (hd h)
    obtain ⟨C, _, hC⟩ :=
      (fderiv ℝ (fderiv ℝ (g (u 0))) 0).toLinearMap.injective_iff_antilipschitz.mp hinj
    have he : ∀ᶠ y in 𝓝[≠] (0 : Plane), fderiv ℝ (g (u y)) y ≠ 0 :=
      (moving_differential_at_critical hh hc).eventually_ne ⟨C, hC⟩
    filter_upwards [hu.eventually (by norm_num), hg, eventually_eventually_nhds.mpr hzero,
      eventually_nhdsWithin_iff.mp he] with y hy hy' hz he' hcrit
    by_contra hne
    have hdu := (hy.differentiableAt one_ne_zero).hasFDerivAt
    rw [hcrit] at hdu
    exact he' hne (critical_leaf hdu hy' hz)
  · filter_upwards [(hu.continuousAt_fderiv one_ne_zero).eventually_ne h] with y hy hcrit
    exact (hy hcrit).elim

/-- The order form of the height argument, using ℓ_t directly. -/
theorem no_extremum_of_antitone_leaf {a b : ℝ} (hu : DifferentiableAt ℝ u 0)
    (hgraphs : ∀ᶠ y in 𝓝 (0 : Plane),
      u y ∈ Icc a b ∧ g (u y) y = 0 ∧ AntitoneOn (fun t => g t y) (Icc a b))
    (hf : ContDiffAt ℝ 2 (g (u 0)) 0)
    (B : Module.Basis (Fin 2) ℝ Plane)
    (hdet : HasFDerivAt u (0 : Plane →L[ℝ] ℝ) 0 →
      (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (g (u 0))) 0 (B i) (B j)).det < 0) :
    ¬ IsLocalExtr u 0 := by
  intro h
  have hz : fderiv ℝ u 0 = 0 := h.fderiv_eq_zero
  have hh := hu.hasFDerivAt
  rw [hz] at hh
  obtain ⟨h₀, he₀, _⟩ := hgraphs.self_of_nhds
  apply no_extremum_of_det_neg hf B (hdet hh)
  rcases h with h | h
  · left
    filter_upwards [h, hgraphs] with y hy hgy
    obtain ⟨hy', he, hm⟩ := hgy
    exact (he₀.trans he.symm).trans_le (hm h₀ hy' hy)
  · right
    filter_upwards [h, hgraphs] with y hy hgy
    obtain ⟨hy', he, hm⟩ := hgy
    exact (hm hy' h₀ hy).trans_eq (he.trans he₀.symm)

end RemovableSingularityLean.FiniteGenus
