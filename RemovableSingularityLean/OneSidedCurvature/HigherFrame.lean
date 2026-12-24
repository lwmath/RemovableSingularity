/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.HigherTensor
public import RemovableSingularityLean.OneSidedCurvature.MassPatch
public import RemovableSingularityLean.OneSidedCurvature.PatchEquation
public import RemovableSingularityLean.OneSidedCurvature.MassGaussBound
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
public import RemovableSingularityLean.LocalGeometry.JOBase
import RemovableSingularityLean.LocalGeometry.JORadial
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Weighted curvature components on a stationary patch

§4. Obtain the trace equation from stationarity in every
orthonormal tangent frame of a normal chart. The Gauss curvature estimate
then gives both bounds for V with constants uniform over the surfaces
and over integrands with the same ellipticity and derivative bounds.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => OrthonormalBasis (Fin 2) ℝ Plane
local notation "D" => fderiv ℝ
local notation "U" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)

variable {S : Set E3} {x n : E3} {φ ν : Plane → E3} {e : Fin 2 → E3}
variable {F : E3 → E3 → ℝ} {l M : ℝ}

/-- The tangent vectors in the formula are derivatives of the given chart. -/
theorem higher_tangent_frame (h : normal_chart S x n φ) (b : Frame) :
    Orthonormal ℝ (D φ 0 ∘ b) ∧ ∀ i, ⟪n,D φ 0 (b i)⟫ = 0 := by
  obtain ⟨j,hj,hplane⟩ := h.2.2.2.2.2.1
  refine ⟨?_, fun i => (hplane _).mpr ⟨b i, (hj _).symm⟩⟩
  rw [show D φ 0 ∘ b = j ∘ b from funext fun _ => hj _]
  exact b.orthonormal.comp_linearIsometry j

/-- Symmetry follows from the C² chart and normal orthogonality. -/
theorem higher_normal_symm (h : normal_chart S x n φ) (hν : ν 0 = n)
    (hd : DifferentiableAt ℝ ν 0) (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0)
    (b : Frame) : (normalMatrix φ ν b).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have hn := norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero)
  have he := h.2.2.1.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (b j) (b i)
  rw [h.shape_identity hν hd ht, h.shape_identity hν hd ht] at he
  exact neg_injective (smul_left_injective ℝ hn he)

/-- Ellipticity of the actual vertical Hessian in an arbitrary tangent frame. -/
theorem higher_frame_elliptic (hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,n))
    (hell : ∀ w, ⟪n,w⟫ = 0 → l * ‖w‖ ^ 2 ≤ D (D (F x)) n w w)
    (hM : ‖joP F (x,n)‖ ≤ M) (he : Orthonormal ℝ e) (ht : ∀ i, ⟪n,e i⟫ = 0) :
    let P := frameHessian (F x) n e
    P.IsSymm ∧ frameElliptic l M P := by
  refine ⟨Matrix.IsSymm.ext fun i j => joP_symmetric hg (e j) (e i),
    frameElliptic_of_hessian he ht ?_⟩
  intro v hv
  refine ⟨hell v hv, (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact (joP F (x,n) v).le_of_opNorm_le ((joP F (x,n)).le_of_opNorm_le hM v) v

/-- Construct local data wherever the surface is embedded, with either
choice of chart orientation allowed in the subsequent estimates. -/
theorem higher_normal_exists (hs : embedded_surface S) (hx : x ∈ S) :
    ∃ (n : E3) (φ ν : Plane → E3), normal_chart S x n φ ∧ ν 0 = n ∧
      ContDiffAt ℝ 1 ν 0 ∧ (∀ᶠ y in 𝓝 0, ‖ν y‖ = 1) ∧
      ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y,D φ y v⟫ = 0 := by
  obtain ⟨n,φ,h⟩ := exists_normal_chart hs hx
  obtain ⟨ν,hν,hd,hu,ht⟩ := h.oriented_normal hs
  exact ⟨n,φ,ν,h,hν,hd,hu,ht⟩

/-- The two-component formula and its quantitative comparison on the half
ball. The frame, chart, moving normal and surface all follow the constants. -/
theorem higher_frame_bounds_uniform (hl : 0 < l) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {x n : E3} {φ ν : Plane → E3}, embedded_surface S →
      massStationary F S → normal_chart S x n φ → x ∈ K →
      ν 0 = n → DifferentiableAt ℝ ν 0 → (∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0) →
      ∀ b : Frame,
        let P := frameHessian (F x) n (D φ 0 ∘ b)
        let A := normalMatrix φ ν b
        let H := mixedNormalTrace F x n
        let B := higherRoot P
        let T := higherTensor P A H
        let V := higherV T
        B.IsSymm ∧ B.PosDef ∧ B * B = P ∧
        T.IsSymm ∧ T.trace = 0 ∧ T = !![T 0 0, T 0 1; T 0 1, -T 0 0] ∧
        V ^ 2 = 1 + H ^ 2 / 4 - P.det * massGauss S x ∧
        c * (1 + gapBaseCurvature S x) ≤ V ∧ V ≤ C * (1 + gapBaseCurvature S x) := by
  have hk : K ⊆ U := closedBall_subset_ball (by norm_num)
  let M := 3 * J₀
  have hM : 0 < M := by unfold M; positivity
  have hd : 0 < l / (2 * J₀) := by positivity
  have hH : 0 ≤ M ^ 2 / (2 * l ^ 2) := by positivity
  obtain ⟨c,C,hc,hC,hscale⟩ := higher_scale_constants hl hM hd hH
  refine ⟨c,C,hc,hC,?_⟩
  intro F hb hh hf hell hjet S x n φ ν hs hstat h hx hν hν' ht b P A H₀ B T V
  have hx' := hk hx
  have hxS : x ∈ S := h.2.1 ▸ h.2.2.2.1.self_of_nhds
  obtain ⟨he,hperp⟩ := higher_tangent_frame h b
  have hg := hf x hx' n (norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero))
  have hj := (hjet x hx n (by rw [h.1]; exact ⟨by norm_num,le_rfl⟩)).2.1
  have hp : ‖joP F (x,n)‖ ≤ M := by
    refine le_trans ?_ (le_mul_of_one_le_left hJ₀.le (by norm_num : (1 : ℝ) ≤ 3))
    refine ContinuousLinearMap.opNorm_le_bound _ hJ₀.le fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hJ₀.le (norm_nonneg _)) fun w => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hg hj v w
  have hh₀ : |H₀| ≤ M := joH_bound hg hj
  obtain ⟨hsym,hell'⟩ := higher_frame_elliptic hg (hell x hx' n h.1) hp he hperp
  obtain ⟨h₁,h₂,_⟩ := higher_det_bounds hl hsym hell'
  obtain ⟨hB,hB',hBB⟩ := higherRoot_spec hl hsym hell'
  obtain ⟨W,ho,hxW,hst⟩ := hstat x ⟨hxS,hx'⟩
  have htr : (P * A).trace = -H₀ :=
    stationary_trace_of_moving_normal_on hl hb hh (fun y hy z hz => (hf y hy z hz).of_le (by decide))
      hs ho hst hxW h hx' hν hν' ht b
  obtain ⟨hT,hT',hmat,hV⟩ := higher_tensor_entries hB hBB (higher_normal_symm h hν hν' ht b) htr
  have hu : ‖ν 0‖ = 1 := hν.symm ▸ h.1
  rw [← massGauss_eq_normalMatrix hs h hu hν' ht b] at hV
  have hP (v) (hv : ⟪n,v⟫ = 0) : l * ‖v‖ ^ 2 ≤ D (D (F x)) n v v ∧
      D (D (F x)) n v v ≤ J₀ * ‖v‖ ^ 2 := by
    refine ⟨hell x hx' n h.1 v hv,?_⟩
    rw [sq,← mul_assoc]
    exact (le_abs_self _).trans (joP_bound hg hj v v)
  obtain ⟨b₀,hcurv⟩ := stationary_shape_bound_on hs h hx' hν hν' ht hl hb hh
    (fun y hy z hz => (hf y hy z hz).of_le (by decide)) hP ho hst hxW hh₀
  have hgauss : massGauss S x ≤ M ^ 2 / (2 * l ^ 2) -
      l / (2 * J₀) * gapBaseCurvature S x ^ 2 := by
    rw [massGauss_eq_normalMatrix hs h hu hν' ht b₀,
      h.gapBaseCurvature_sq hs hu hν' ht b₀]
    exact hcurv
  exact ⟨hB,hB',hBB,hT,hT',hmat,hV,
    hscale (one_le_higherV T) (Real.sqrt_nonneg _) h₁ h₂ hh₀
      hgauss (mass_gauss_abs_le hs hxS) hV⟩

theorem higher_frame_bounds (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {S : Set E3} {x n : E3} {φ ν : Plane → E3}, embedded_surface S →
      massStationary F S → normal_chart S x n φ → x ∈ K →
      ν 0 = n → DifferentiableAt ℝ ν 0 → (∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, D φ y v⟫ = 0) →
      ∀ b : Frame,
        let P := frameHessian (F x) n (D φ 0 ∘ b)
        let A := normalMatrix φ ν b
        let H := mixedNormalTrace F x n
        let B := higherRoot P
        let T := higherTensor P A H
        let V := higherV T
        B.IsSymm ∧ B.PosDef ∧ B * B = P ∧
        T.IsSymm ∧ T.trace = 0 ∧ T = !![T 0 0, T 0 1; T 0 1, -T 0 0] ∧
        V ^ 2 = 1 + H ^ 2 / 4 - P.det * massGauss S x ∧
        c * (1 + gapBaseCurvature S x) ≤ V ∧ V ≤ C * (1 + gapBaseCurvature S x) := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨c,C,hc,hC,h⟩ := higher_frame_bounds_uniform hl hJ₀
  exact ⟨c,C,hc,hC,h hb hh hf hell hjet⟩

end RemovableSingularityLean.OneSidedCurvature
