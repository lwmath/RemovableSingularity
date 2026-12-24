/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherRoot
public import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.LocalGeometry.GBJetTrace
import RemovableSingularityLean.LocalGeometry.ChartHessian
import RemovableSingularityLean.FiniteGenus.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Anisotropic determinant identity on a stationary patch

§2. Use the positive square root of the vertical Hessian
restricted to the tangent plane. The identity holds in every orthonormal
tangent frame. Only the estimate uses a principal frame internally.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Metric Filter Topology FiniteGenus RemovalCriteria OneSidedCurvature
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1

/-- At each point of a stationary patch the constants depend only on
lower ellipticity and the joint Hessian bound. The chart and moving unit
normal exist locally. The formula also applies to every other choice. -/
theorem dt_det_on {l L : ℝ} (hl : 0 < l) (hL : 0 < L) {F : E3 → E3 → ℝ}
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)
    (h₂ : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ‖D (D (Function.uncurry F)) (y,n)‖ ≤ L)
    {S W : Set E3} {x : E3} (hs : embedded_surface S) (ho : IsOpen W)
    (hstat : stationary F S (W \ {x})) (hxS : x ∈ S) (hxW : x ∈ W) (hx : x ∈ U) :
    0 < l / (2 * L) ∧
    massGauss S x ≤ (3 * L) ^ 2 / (2 * l ^ 2) - l / (2 * L) * gapBaseCurvature S x ^ 2 ∧
    (∃ (n : E3) (φ ν : Plane → E3), normal_chart S x n φ ∧ ν 0 = n ∧
      ContDiffAt ℝ 1 ν 0 ∧ (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) ∧
      ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0) ∧
    ∀ {n : E3} {φ ν : Plane → E3}, normal_chart S x n φ → ν 0 = n →
      DifferentiableAt ℝ ν 0 → (∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0) →
      ∀ b : Frame,
        let P := frameHessian (F x) n (D φ 0 ∘ b)
        let A := normalMatrix φ ν b
        let R := higherRoot P
        l ^ 2 ≤ P.det ∧ P.det ≤ L ^ 2 ∧ R.IsSymm ∧ R.PosDef ∧ R * R = P ∧
        2 * P.det * massGauss S x =
          mixedNormalTrace F x n ^ 2 - ∑ i, ∑ j, (R * A * R) i j ^ 2 := by
  have bounds (n : E3) (hn : ‖n‖ = 1) :
      (∀ w, ⟪n, w⟫ = 0 → l * ‖w‖ ^ 2 ≤ D (D (F x)) n w w ∧
        D (D (F x)) n w w ≤ L * ‖w‖ ^ 2) ∧ |mixedNormalTrace F x n| ≤ 3 * L := by
    have hg := hf x hx n (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
    obtain ⟨hp, ht⟩ := graphbound_joint_components (chart_vertical_hessian hg)
      (graphbound_trace_identity hg)
    have hJ := h₂ x hx n hn
    refine ⟨fun w hw => ⟨hell x hx n hn w hw, ?_⟩,
      ht.trans (mul_le_mul_of_nonneg_left hJ (by norm_num))⟩
    rw [sq, ← mul_assoc]
    exact (le_abs_self _).trans ((D (D (F x)) n w).le_of_opNorm_le
      ((D (D (F x)) n).le_of_opNorm_le (hp.trans hJ) w) w)
  have he := higher_normal_exists hs hxS
  refine ⟨div_pos hl (mul_pos two_pos hL), ?_, he, ?_⟩
  · obtain ⟨n,φ,ν,h,hν,hd,hu,ht⟩ := he
    have hd' := hd.differentiableAt one_ne_zero
    obtain ⟨hp,hH⟩ := bounds n h.1
    obtain ⟨b,hb'⟩ := stationary_shape_bound_on hs h hx hν hd' ht hl hb hh hf hp ho hstat hxW hH
    rw [massGauss_eq_normalMatrix hs h hu.self_of_nhds hd' ht b,
      h.gapBaseCurvature_sq hs hu.self_of_nhds hd' ht b]
    exact hb'
  · intro n φ ν h hν hd ht b P A R
    obtain ⟨he',hperp⟩ := higher_tangent_frame h b
    have hc : ContDiffAt ℝ 2 (F x) n :=
      (hf x hx n (norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero))).comp
        (f := fun z => (x,z)) n (contDiffAt_const.prodMk contDiffAt_id)
    have hsym : P.IsSymm := Matrix.IsSymm.ext fun i j =>
      hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) _ _
    have hP : frameElliptic l L P := frameElliptic_of_hessian he' hperp (bounds n h.1).1
    obtain ⟨h₁,h₂',_⟩ := higher_det_bounds hl hsym hP
    obtain ⟨hR,hpos,hsq⟩ := higherRoot_spec hl hsym hP
    have htr := stationary_trace_of_moving_normal_on hl hb hh hf hs ho hstat hxW h hx hν hd ht b
    refine ⟨h₁,h₂',hR,hpos,hsq,?_⟩
    rw [massGauss_eq_normalMatrix hs h (hν.symm ▸ h.1) hd ht b]
    exact det_identity_of_stationarity A P R (higher_normal_symm h hν hd ht b) hR hsq htr

end RemovableSingularityLean.LocalGeometry
