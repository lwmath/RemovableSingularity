/-
Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved.
-/
module

public import RemovableSingularityLean.FiniteGenus.Tangencies
public import RemovableSingularityLean.RemovalCriteria.BarrierContact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No interior extrema of the implicit height

§3. At a critical point compare the C¹ height to the
restriction of the fixed C² leaf. Monotonicity transfers either local
extremum to that leaf, contradicting its negative Hessian determinant.
-/

public section

open Set Filter Topology

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem det_nonneg_of_negative_form {Q : Plane →L[ℝ] Plane →L[ℝ] ℝ}
    (hn : ∀ v, Q v v ≤ 0) {x y : Plane} (hs : Q y x = Q x y) :
    0 ≤ Q x x * Q y y - Q x y ^ 2 := by
  have h (u v : Plane) (he : Q v u = Q u v) (hu : Q u u < 0) :
      0 ≤ Q u u * Q v v - Q u v ^ 2 := by
    have hc := hn (Q u u • v - Q u v • u)
    simp only [map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, he] at hc
    by_contra! hneg
    have hp := mul_pos_of_neg_of_neg hu hneg
    linarith only [hc, hp]
  rcases (hn x).eq_or_lt with hx | hx
  · rcases (hn y).eq_or_lt with hy | hy
    · have hp := hn (x + y)
      have hm := hn (x - y)
      simp only [map_add, map_sub, add_apply, sub_apply,
        hx, hy, hs] at hp hm
      have hxy : Q x y = 0 := by linarith
      simp [hx, hxy]
    rw [mul_comm, ← hs]
    exact h y x hs.symm hy
  exact h x y hs hx

/-- A negative Hessian determinant in any chart basis rules out both
types of local extremum of the smooth restricted defining function. -/
theorem no_extremum_of_det_neg {f : Plane → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (b : Module.Basis (Fin 2) ℝ Plane)
    (hd : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) 0 (b i) (b j)).det < 0) :
    ¬ IsLocalExtr f 0 := by
  let Q := fderiv ℝ (fderiv ℝ f) 0
  have hs : Q (b 1) (b 0) = Q (b 0) (b 1) :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.of_apply] at hd
  change Q _ _ * Q _ _ - Q _ _ * Q _ _ < 0 at hd
  rw [hs, ← sq] at hd
  rintro (hmin | hmax)
  · have hn := RemovalCriteria.hessian_nonpos_of_localMax hf.neg hmin.neg
    have he : fderiv ℝ (fun x => -f x) = -fderiv ℝ f := funext fun _ => fderiv_neg
    have hQ (v) : (-Q) v v ≤ 0 := by
      have hv := hn v
      rw [he, fderiv_neg] at hv
      exact hv
    have h' := det_nonneg_of_negative_form hQ
      (show (-Q) (b 1) (b 0) = (-Q) (b 0) (b 1) by simp only [neg_apply, hs])
    simp only [neg_apply, neg_mul_neg, neg_sq] at h'
    exact hd.not_ge h'
  · exact hd.not_ge (det_nonneg_of_negative_form
      (RemovalCriteria.hessian_nonpos_of_localMax hf hmax) hs)

/-- Order transfer from a C¹ height to the restriction of one fixed
leaf, which has C² regularity. At an extremum the first derivative
of the implicit height vanishes. -/
theorem no_height_extremum {u z : Plane → ℝ} {a b : ℝ} {v : Plane → ℝ → ℝ}
    (hu : DifferentiableAt ℝ u 0)
    (hgraphs : ∀ᶠ y in 𝓝 (0 : Plane),
      u y ∈ Icc a b ∧ v y (u y) = z y ∧ StrictMonoOn (v y) (Icc a b))
    (hf : ContDiffAt ℝ 2 (fun y => z y - v y (u 0)) 0)
    (B : Module.Basis (Fin 2) ℝ Plane)
    (hdet : HasFDerivAt u (0 : Plane →L[ℝ] ℝ) 0 →
      (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (fun y => z y - v y (u 0))) 0
        (B i) (B j)).det < 0) : ¬ IsLocalExtr u 0 := by
  intro h
  have hz : fderiv ℝ u 0 = 0 := h.fderiv_eq_zero
  have hd := hdet (by rw [← hz]; exact hu.hasFDerivAt)
  obtain ⟨h₀, he₀, _⟩ := hgraphs.self_of_nhds
  apply no_extremum_of_det_neg hf B hd
  rcases h with h | h
  · left
    filter_upwards [h, hgraphs] with y hy hgy
    obtain ⟨hy', he, hm⟩ := hgy
    change z 0 - v 0 (u 0) ≤ z y - v y (u 0)
    rw [he₀, sub_self]
    exact sub_nonneg.mpr ((hm.monotoneOn h₀ hy' hy).trans_eq he)
  · right
    filter_upwards [h, hgraphs] with y hy hgy
    obtain ⟨hy', he, hm⟩ := hgy
    change z y - v y (u 0) ≤ z 0 - v 0 (u 0)
    rw [he₀, sub_self]
    exact sub_nonpos.mpr (he.symm.trans_le (hm.monotoneOn hy' h₀ hy))

end RemovableSingularityLean.FiniteGenus
