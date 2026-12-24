/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.GaugeInverse
public import RemovableSingularityLean.RemovalCriteria.StationaryExtension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The moving support field in the Wulff argument

§3. The level sets use the integrand frozen at zero. The test
field uses the support point at the current position. Only derivatives
appearing in H2 are used to estimate the change between these two positions.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric InnerProductSpace Function
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {G : E → E → ℝ} {x n e : E} {l U B R : ℝ}

/-- The field Y in §3. -/
@[expose] noncomputable def wulffField (G : E → E → ℝ) (x : E) : E :=
  wulffGauge (G 0) x • gradient (G x) (wulffDirection (G 0) x)

/-- Contraction of G I − n ⊗ DₙG with the field differential L. -/
@[expose] noncomputable def anisotropicContraction (G : E → E → ℝ)
    (x n : E) (L : E →L[ℝ] E) : ℝ :=
  G x n * ∑ i, ⟪b₃ i, L (b₃ i)⟫ - ⟪n, L (gradient (G x) n)⟫

/-- In coordinates this is the contraction used in the stationarity test. -/
theorem firstVariationDensity_eq_contraction (G : E → E → ℝ) (Y : E → E) (x n : E) :
    firstVariationDensity G Y x n = fderiv ℝ (fun z => G z n) x (Y x) +
      anisotropicContraction G x n (fderiv ℝ Y x) := by
  unfold firstVariationDensity anisotropicContraction
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 2
  rw [← (b₃).sum_repr' (gradient (G x) n), map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_smul_right, real_inner_comm (gradient (G x) n) (b₃ i),
    inner_gradient_left, mul_comm]

private theorem contraction_sub (L M : E →L[ℝ] E) :
    anisotropicContraction G x n (L - M) =
      anisotropicContraction G x n L - anisotropicContraction G x n M := by
  simp only [anisotropicContraction, sub_apply, inner_sub_right, Finset.sum_sub_distrib]
  ring

private theorem contraction_add (L M : E →L[ℝ] E) :
    anisotropicContraction G x n (L + M) =
      anisotropicContraction G x n L + anisotropicContraction G x n M := by
  simp only [anisotropicContraction, add_apply, inner_add_right, Finset.sum_add_distrib]
  ring

private theorem contraction_smul (t : ℝ) (L : E →L[ℝ] E) :
    anisotropicContraction G x n (t • L) = t * anisotropicContraction G x n L := by
  simp only [anisotropicContraction, smul_apply, real_inner_smul_right, ← Finset.mul_sum]
  ring

private theorem contraction_smulRight (L : E →L[ℝ] ℝ) (Y : E) :
    anisotropicContraction G x n (L.smulRight Y) =
      G x n * L Y - L (gradient (G x) n) * ⟪n, Y⟫ := by
  have heq : ∑ i, ⟪b₃ i, L.smulRight Y (b₃ i)⟫ = L Y := by
    conv => rhs; rw [← (b₃).sum_repr' Y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_right, map_smul,
      smul_eq_mul, mul_comm]
  rw [anisotropicContraction, heq, ContinuousLinearMap.smulRight_apply, real_inner_smul_right]

private theorem normal_euler (hh : ∀ (z : E) (t : ℝ), G x (t • z) = |t| * G x z)
    (hd : DifferentiableAt ℝ (G x) n) : ⟪gradient (G x) n, n⟫ = G x n := by
  rw [inner_gradient_left]
  have h := hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ))
  rw [one_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
  rw [hh, abs_of_pos hr, smul_eq_mul]

/-- The trace of the anisotropic first variation tensor is 2G. -/
theorem anisotropicContraction_id
    (hh : ∀ (z : E) (t : ℝ), G x (t • z) = |t| * G x z)
    (hd : DifferentiableAt ℝ (G x) n) :
    anisotropicContraction G x n (ContinuousLinearMap.id ℝ E) = 2 * G x n := by
  have he (i : Fin 3) : ‖b₃ i‖ = 1 := (b₃).orthonormal.1 i
  simp only [anisotropicContraction, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    he, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [real_inner_comm (gradient (G x) n) n, normal_euler hh hd]
  ring

private theorem norm_contraction_le (hn : ‖n‖ = 1) (hg : ‖G x n‖ ≤ U)
    (hgrad : ‖gradient (G x) n‖ ≤ B) (L : E →L[ℝ] E) :
    ‖anisotropicContraction G x n L‖ ≤ (3 * U + B) * ‖L‖ := by
  have ht : ‖∑ i, ⟪b₃ i, L (b₃ i)⟫‖ ≤ 3 * ‖L‖ := by
    apply (norm_sum_le _ _).trans
    have hsum : ∑ _i : Fin 3, ‖L‖ = 3 * ‖L‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans ?_
    have he := (b₃).orthonormal.1 i
    rw [he, one_mul]
    exact (L.le_opNorm _).trans (by rw [he, mul_one])
  have hn' : ‖⟪n, L (gradient (G x) n)⟫‖ ≤ ‖L‖ * B := by
    apply (norm_inner_le_norm _ _).trans
    rw [hn, one_mul]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _))
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  apply (add_le_add (mul_le_mul hg ht (norm_nonneg _) ((norm_nonneg _).trans hg)) hn').trans
  exact le_of_eq (by ring)

/-- The extra term for a scalar weight is exactly the rank-one contraction. -/
theorem firstVariationDensity_smul {f : E → ℝ} {Y : E → E}
    (hf : DifferentiableAt ℝ f x) (hY : DifferentiableAt ℝ Y x) :
    firstVariationDensity G (f • Y) x n =
      f x * firstVariationDensity G Y x n +
        anisotropicContraction G x n ((fderiv ℝ f x).smulRight (Y x)) := by
  rw [firstVariationDensity_eq_contraction, firstVariationDensity_eq_contraction,
    show (f • Y) x = f x • Y x from rfl, map_smul, smul_eq_mul, fderiv_smul hf hY,
    contraction_add, contraction_smul]
  ring

private theorem nonzero_unit (he : ‖e‖ = 1) : e ≠ 0 :=
  norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)

private theorem fiber_smooth (h : ContDiffAt ℝ 3 (uncurry G) (x, e)) :
    ContDiffAt ℝ 3 (G x) e := by
  have hp : ContDiffAt ℝ 3 (fun z : E => (x, z)) e :=
    contDiffAt_const.prodMk contDiffAt_id
  exact h.comp e hp

private theorem grad_smooth (h : ContDiffAt ℝ 3 (uncurry G) (x, e)) :
    ContDiffAt ℝ 2 (uncurry fun y => gradient (G y)) (x, e) := by
  have ha : ContDiffAt ℝ 3 (fun p : (E × E) × E => (p.1.1, p.2)) ((x, e), e) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hg : ContDiffAt ℝ 3 (uncurry fun p : E × E => G p.1) ((x, e), e) :=
    h.comp (f := fun p : (E × E) × E => (p.1.1, p.2)) ((x, e), e) ha
  have hd : ContDiffAt ℝ 2 (fun p : E × E => fderiv ℝ (G p.1) p.2) (x, e) :=
    hg.fderiv contDiffAt_snd (by norm_num)
  exact (toDual ℝ E).symm.contDiff.contDiffAt.comp _ hd

private theorem norm_gradient_eq (f : E → ℝ) (z : E) :
    ‖gradient f z‖ = ‖fderiv ℝ f z‖ :=
  (toDual ℝ E).symm.norm_map _

private theorem norm_change_from_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hR : 0 < R) (hx : x ∈ ball (0 : E) R)
    (hd : ∀ y ∈ ball (0 : E) R, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ ball (0 : E) R, ‖fderiv ℝ f y‖ ≤ B) :
    ‖f x - f 0‖ ≤ B * ‖x‖ := by
  simpa only [sub_zero] using (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
    hd hb (mem_ball_self hR) hx

/-- Split the derivative of a support point into its position and direction terms. -/
private theorem derivative_on_graph {A : E → E → E} {d : E → E}
    (ha : DifferentiableAt ℝ (uncurry A) (x, d x))
    (hd : DifferentiableAt ℝ d x) (v : E) :
    fderiv ℝ (fun y => A y (d y)) x v =
      fderiv ℝ (fun y => A y (d x)) x v + fderiv ℝ (A x) (d x) (fderiv ℝ d x v) := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hd.hasFDerivAt
  have hx := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (d x) x)
  have he := (hasFDerivAt_const (𝕜 := ℝ) x (d x)).prodMk (hasFDerivAt_id (d x))
  let L := fderiv ℝ (uncurry A) (x, d x)
  have h₁ : HasFDerivAt (fun y => A y (d y)) (L.comp ((ContinuousLinearMap.id ℝ E).prod
      (fderiv ℝ d x))) x := ha.hasFDerivAt.comp
        (f := fun y => (y, d y)) (g := uncurry A) x hp
  have h₂ : HasFDerivAt (fun y => A y (d x)) (L.comp ((ContinuousLinearMap.id ℝ E).prod
      (0 : E →L[ℝ] E))) x := ha.hasFDerivAt.comp
        (f := fun y => (y, d x)) (g := uncurry A) x hx
  have h₃ : HasFDerivAt (A x) (L.comp ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
      (d x) := ha.hasFDerivAt.comp (f := fun z => (x, z)) (g := uncurry A) _ he
  rw [h₁.fderiv, h₂.fderiv, h₃.fderiv]
  change L (v, fderiv ℝ d x v) = L (v, 0) + L (0, fderiv ℝ d x v)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem field_derivative_error {ρ : E → ℝ} {d : E → E} {A : E → E → E}
    (hρ : DifferentiableAt ℝ ρ x) (hd : DifferentiableAt ℝ d x)
    (ha : DifferentiableAt ℝ (uncurry A) (x, d x))
    (hfrozen : ∀ v, ρ x • fderiv ℝ (A 0) (d x) (fderiv ℝ d x v) =
      v - fderiv ℝ ρ x v • A 0 (d x)) (v : E) :
    (fderiv ℝ (fun y => ρ y • A y (d y)) x - ContinuousLinearMap.id ℝ E) v =
      ρ x • (fderiv ℝ (fun y => A y (d x)) x v +
        (fderiv ℝ (A x) (d x) - fderiv ℝ (A 0) (d x)) (fderiv ℝ d x v)) +
      fderiv ℝ ρ x v • (A x (d x) - A 0 (d x)) := by
  have ha' : DifferentiableAt ℝ (fun y => A y (d y)) x :=
    ha.comp (f := fun y => (y, d y)) (g := uncurry A) x (differentiableAt_id.prodMk hd)
  rw [(hρ.hasFDerivAt.fun_smul ha'.hasFDerivAt).fderiv, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    derivative_on_graph ha hd, sub_apply, smul_add, smul_add, smul_sub, smul_sub, hfrozen]
  abel

private theorem field_error_bound {s b L D : ℝ} {d a p w v : E} {H : E →L[ℝ] E}
    (hs : 0 < s) (hB : 0 < B) (hU : 0 < U) (hL : 0 ≤ L)
    (hd : ‖d‖ ≤ B * ‖v‖) (hH : ‖H‖ ≤ B * (s * U)) (hw : ‖w‖ ≤ D / s * ‖v‖)
    (hb : ‖b‖ ≤ L * ‖v‖) (ha : ‖a‖ ≤ B * (s * U))
    (hp : p = s • (d + H w) + b • a) :
    ‖p‖ ≤ ((B + B * U * D + L * B * U) * s) * ‖v‖ := by
  have hHw : ‖H w‖ ≤ B * U * D * ‖v‖ := by
    refine ((H.le_opNorm _).trans (mul_le_mul hH hw (norm_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by field_simp)
  rw [hp]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hd hHw)) hs.le)
    (mul_le_mul hb ha (norm_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

private theorem variation_arithmetic {A Z W s D : ℝ} (hl : 0 < l) (hU : 0 < U)
    (hB : 0 < B) (hD : 0 ≤ D) (hs : 0 < s) (hA : l ≤ A)
    (hw : |W| ≤ B * (s * B)) (hz : |Z - 2 * A| ≤ (3 * U + B) * (D * s)) :
    (2 - (B ^ 2 + (3 * U + B) * D) / l * s) * A ≤ W + Z := by
  let C := B ^ 2 + (3 * U + B) * D
  have hscale : C / l * s * l ≤ C / l * s * A :=
    mul_le_mul_of_nonneg_left hA (by unfold C; positivity)
  rw [mul_right_comm _ s l, div_mul_cancel₀ _ hl.ne'] at hscale
  unfold C at hscale
  linarith only [hscale, (abs_le.mp hw).1, (abs_le.mp hz).1]

variable (hR : 0 < R) (hl : 0 < l) (hB : 0 < B)
  (hh : ∀ y ∈ ball (0 : E) R, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
  (hc : ∀ y ∈ ball (0 : E) R, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (uncurry G) (y, z))
  (hb : ∀ y ∈ ball (0 : E) R, ∀ z, ‖z‖ = 1 → l ≤ G y z ∧ G y z ≤ U)
  (ht : ∀ y ∈ ball (0 : E) R, ∀ z, ‖z‖ = 1 → ∀ v : E, ⟪z, v⟫ = 0 →
    l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G y)) z v v)
  (hreg : ∀ y ∈ ball (0 : E) R, ∀ z, ‖z‖ = 1 →
    ‖fderiv ℝ (fun p => G p z) y‖ ≤ B ∧ ‖fderiv ℝ (G y) z‖ ≤ B ∧
    ‖fderiv ℝ (fun p => gradient (G p) z) y‖ ≤ B ∧
    ‖fderiv ℝ (fun p => fderiv ℝ (gradient (G p)) z) y‖ ≤ B)

include hR hc hreg in
/-- The three comparisons in position use only the indicated partial
derivatives of G, including the mixed third derivative for the Hessian. -/
private theorem moving_support_change (hx : x ∈ ball (0 : E) R) (he : ‖e‖ = 1) :
    ‖G x e - G 0 e‖ ≤ B * ‖x‖ ∧
    ‖gradient (G x) e - gradient (G 0) e‖ ≤ B * ‖x‖ ∧
    ‖fderiv ℝ (gradient (G x)) e - fderiv ℝ (gradient (G 0)) e‖ ≤ B * ‖x‖ := by
  have hc' (y) (hy : y ∈ ball (0 : E) R) := hc y hy e (nonzero_unit he)
  have hp (y : E) : ContDiffAt ℝ 3 (fun p : E => (p, e)) y :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨norm_change_from_zero (f := fun p => G p e) hR hx ?_
      (fun y hy => (hreg y hy _ he).1),
    norm_change_from_zero (f := fun p => gradient (G p) e) hR hx ?_
      (fun y hy => (hreg y hy _ he).2.2.1),
    norm_change_from_zero (f := fun p => fderiv ℝ (gradient (G p)) e) hR hx ?_
      (fun y hy => (hreg y hy _ he).2.2.2)⟩
  · intro y hy
    exact ((hc' y hy).comp (f := fun p => (p, e)) y (hp y)).differentiableAt (by norm_num)
  · intro y hy
    have hg := grad_smooth (hc' y hy)
    exact (hg.comp (f := fun p => (p, e)) y ((hp y).of_le (by norm_num))).differentiableAt
      (by norm_num)
  · intro y hy
    have hd : ContDiffAt ℝ 1 (fun p => fderiv ℝ (gradient (G p)) e) y :=
      (grad_smooth (hc' y hy)).fderiv (g := fun _ => e) contDiffAt_const (by norm_num)
    exact hd.differentiableAt one_ne_zero

include hR hl hh hc hb ht

/-- At every point in the punctured chart the moving field is C². -/
theorem contDiffAt_wulffField (hx : x ∈ ball (0 : E) R) (hx₀ : x ≠ 0) :
    ContDiffAt ℝ 2 (wulffField G) x := by
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hcf (z) (hz : z ≠ 0) := fiber_smooth (hc _ h₀ z hz)
  have he := (wulffDirection_spec hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀).1
  obtain ⟨hρ, hd⟩ := contDiffAt_wulffGauge_direction hl (hh _ h₀) hcf
    (hb _ h₀) (ht _ h₀) hx₀
  have ha := grad_smooth (hc x hx _ (nonzero_unit he))
  exact hρ.smul (ha.comp (f := fun y => (y, wulffDirection (G 0) y)) x
    (contDiffAt_id.prodMk hd))

/-- The first variation density of a radial multiple of Y, with the scalar
derivative evaluated at the frozen radius. -/
theorem firstVariationDensity_radial_wulffField (hx : x ∈ ball (0 : E) R)
    (hx₀ : x ≠ 0) {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a (wulffGauge (G 0) x)) (n : E) :
    firstVariationDensity G ((f ∘ wulffGauge (G 0)) • wulffField G) x n =
      f (wulffGauge (G 0) x) * firstVariationDensity G (wulffField G) x n +
      a * anisotropicContraction G x n
        ((fderiv ℝ (wulffGauge (G 0)) x).smulRight (wulffField G x)) := by
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hcf (z) (hz : z ≠ 0) := fiber_smooth (hc _ h₀ z hz)
  have hρ := (contDiffAt_wulffGauge_direction hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀).1
  have hg := hf.comp_hasFDerivAt x (hρ.differentiableAt (by norm_num)).hasFDerivAt
  have hY := (contDiffAt_wulffField hR hl hh hc hb ht hx hx₀).differentiableAt (by norm_num)
  have hL (L : E →L[ℝ] ℝ) (v : E) : (a • L).smulRight v = a • L.smulRight v := by
    apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_assoc]
  rw [firstVariationDensity_smul hg.differentiableAt hY, hg.fderiv, hL,
    contraction_smul, Function.comp_apply]

include hB hreg in
/-- Uniform bound for DY − I in §3. The difference between the
vertical Hessians cancels the inverse radius in the bound for De. -/
theorem norm_fderiv_wulffField_sub_id_le (hx : x ∈ ball (0 : E) R) (hx₀ : x ≠ 0) :
    ‖fderiv ℝ (wulffField G) x - ContinuousLinearMap.id ℝ E‖ ≤
      (B + B * U * ((1 + U / l) / l) + l⁻¹ * B * U) * wulffGauge (G 0) x := by
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hcf (z) (hz : z ≠ 0) := fiber_smooth (hc _ h₀ z hz)
  have hc₂ (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (G 0) z := (hcf z hz).of_le (by norm_num)
  have he := (wulffDirection_spec hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀).1
  have hu := hl.trans_le ((hb _ h₀ _ he).1.trans (hb _ h₀ _ he).2)
  have hs := wulffGauge_pos hl hc₂ (hb _ h₀) hx₀
  have hcomp := (div_le_iff₀ hu).mp (wulffGauge_comparable hl hc₂ (hb _ h₀) x).1
  have hbu := mul_le_mul_of_nonneg_left hcomp hB.le
  obtain ⟨_, hgrad, hhess⟩ := moving_support_change hR hc hreg hx he
  obtain ⟨hρ, hd⟩ := contDiffAt_wulffGauge_direction hl (hh _ h₀) hcf
    (hb _ h₀) (ht _ h₀) hx₀
  have ha := grad_smooth (hc x hx _ (nonzero_unit he))
  have hfr := wulffGauge_smul_fderiv_gradient hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀
  have hde := norm_fderiv_wulffDirection_le hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀
  have hdr := norm_fderiv_wulffGauge_le hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have herr := field_derivative_error (hρ.differentiableAt (by norm_num))
    (hd.differentiableAt (by norm_num)) (ha.differentiableAt (by norm_num)) hfr v
  exact field_error_bound hs hB hu (inv_nonneg.mpr hl.le)
    (ContinuousLinearMap.le_of_opNorm_le _ (hreg _ hx _ he).2.2.1 v) (hhess.trans hbu)
    (ContinuousLinearMap.le_of_opNorm_le _ hde v) (ContinuousLinearMap.le_of_opNorm_le _ hdr v)
    (hgrad.trans hbu) herr

/-- The rank-one contraction is the difference of the two products in
`slab`, with exactly the frozen denominator (§3). -/
theorem anisotropicContraction_wulffField (hx : x ∈ ball (0 : E) R)
    (hx₀ : x ≠ 0) (n : E) :
    let e := wulffDirection (G 0) x
    anisotropicContraction G x n
      ((fderiv ℝ (wulffGauge (G 0)) x).smulRight (wulffField G x)) =
      wulffGauge (G 0) x / G 0 e *
        (G x n * G x e - fderiv ℝ (G x) e n * fderiv ℝ (G x) n e) := by
  let e := wulffDirection (G 0) x
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hcf (z) (hz : z ≠ 0) := fiber_smooth (hc _ h₀ z hz)
  have hc₂ (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (G 0) z := (hcf z hz).of_le (by norm_num)
  obtain ⟨he, hval, _⟩ := wulffDirection_spec hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀
  have hgrad := hasGradientAt_wulffGauge hl (hh _ h₀) hc₂ (hb _ h₀) (ht _ h₀) hx₀ he hval
  have hρ (v : E) : fderiv ℝ (wulffGauge (G 0)) x v = (G 0 e)⁻¹ * ⟪e, v⟫ := by
    rw [hgrad.hasFDerivAt.fderiv, toDual_apply_apply, real_inner_smul_left]
  have heu := normal_euler (hh x hx)
    ((fiber_smooth (hc x hx _ (nonzero_unit he))).differentiableAt (by norm_num))
  dsimp only
  rw [contraction_smulRight, hρ, hρ, wulffField, real_inner_smul_right,
    real_inner_comm (gradient (G x) e) e, heu,
    real_inner_comm (gradient (G x) n) e, inner_gradient_left,
    real_inner_smul_right, real_inner_comm (gradient (G x) e) n, inner_gradient_left]
  ring

include hB hreg in
/-- Pointwise control of the term created by differentiating a radial cutoff.
The smallness condition involves only the local bounds and the frozen radius. -/
theorem wulffField_cutoff_bounds (hx : x ∈ ball (0 : E) R)
    (hx₀ : x ≠ 0) (hn : ‖n‖ = 1)
    (hsmall : B * (wulffGauge (G 0) x * U) ≤
      min ((l / 2) ^ 2 / 2) (l / 2 / U) / 4 * l) :
    let c := min ((l / 2) ^ 2 / 2) (l / 2 / U)
    let T := anisotropicContraction G x n
      ((fderiv ℝ (wulffGauge (G 0)) x).smulRight (wulffField G x))
    0 ≤ T ∧ T ≤ (2 - c / 2) * wulffGauge (G 0) x * G x n := by
  let e := wulffDirection (G 0) x
  let c := min ((l / 2) ^ 2 / 2) (l / 2 / U)
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hcf (z) (hz : z ≠ 0) := fiber_smooth (hc _ h₀ z hz)
  have hc₂ (y) (hy : y ∈ ball (0 : E) R) (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (G y) z :=
    (fiber_smooth (hc _ hy z hz)).of_le (by norm_num)
  have he : ‖e‖ = 1 := (wulffDirection_spec hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀).1
  have hle := (hb _ h₀ _ he).1
  have hlu := hle.trans (hb _ h₀ _ he).2
  have hu := hl.trans_le hlu
  have hs := wulffGauge_pos hl (hc₂ _ h₀) (hb _ h₀) hx₀
  have hcmp := (div_le_iff₀ hu).mp (wulffGauge_comparable hl (hc₂ _ h₀) (hb _ h₀) x).1
  have hcpos : 0 < c ∧ c ≤ 1 := slab_constant (half_pos hl) ((half_le_self hl.le).trans hlu)
  have hchange := (moving_support_change hR hc hreg hx he).1
  rw [Real.norm_eq_abs] at hchange
  have hratio : G x e ≤ (1 + c / 4) * G 0 e := by
    have h := (le_abs_self _).trans (hchange.trans
      ((mul_le_mul_of_nonneg_left hcmp hB.le).trans hsmall))
    have h' := h.trans (mul_le_mul_of_nonneg_left hle (div_nonneg hcpos.1.le (by norm_num)))
    rw [add_mul, one_mul, add_comm]
    exact sub_le_iff_le_add.mp h'
  obtain ⟨hlo, hhi⟩ := slab_of_elliptic hl (hh _ hx) (hc₂ _ hx) (hb _ hx) (ht _ hx) hn he
  dsimp only
  rw [anisotropicContraction_wulffField hR hl hh hc hb ht hx hx₀ n]
  exact wulff_cutoff_bounds hcpos.2 hs.le (hl.le.trans (hb _ hx _ hn).1)
    (hl.trans_le hle) ((div_le_iff₀ (hl.trans_le hle)).mpr hratio)
    ((mul_nonneg hcpos.1.le (sq_nonneg _)).trans hlo) hhi

include hreg in
/-- The support field vanishes at least linearly in the frozen radius. -/
theorem norm_wulffField_le (hx : x ∈ ball (0 : E) R) (hx₀ : x ≠ 0) :
    ‖wulffField G x‖ ≤ wulffGauge (G 0) x * B := by
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hcf (z) (hz : z ≠ 0) := fiber_smooth (hc _ h₀ z hz)
  have hc₂ (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (G 0) z := (hcf z hz).of_le (by norm_num)
  have he := (wulffDirection_spec hl (hh _ h₀) hcf (hb _ h₀) (ht _ h₀) hx₀).1
  have hs := wulffGauge_pos hl hc₂ (hb _ h₀) hx₀
  rw [wulffField, norm_smul, Real.norm_of_nonneg hs.le, norm_gradient_eq]
  exact mul_le_mul_of_nonneg_left (hreg _ hx _ he).2.1 hs.le

include hB hreg

/-- §3. The error in the field derivative and the explicit
position derivative term are both absorbed using the lower bound in H1. -/
theorem le_firstVariationDensity_wulffField (hx : x ∈ ball (0 : E) R)
    (hx₀ : x ≠ 0) (hn : ‖n‖ = 1) :
    let D := B + B * U * ((1 + U / l) / l) + l⁻¹ * B * U
    let C := (B ^ 2 + (3 * U + B) * D) / l
    (2 - C * wulffGauge (G 0) x) * G x n ≤ firstVariationDensity G (wulffField G) x n := by
  let D := B + B * U * ((1 + U / l) / l) + l⁻¹ * B * U
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have hc₂ (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (G 0) z :=
    (fiber_smooth (hc _ h₀ z hz)).of_le (by norm_num)
  have hs := wulffGauge_pos hl hc₂ (hb _ h₀) hx₀
  have h₁ := hb _ hx _ hn
  have hgn := hl.trans_le h₁.1
  have hU := hgn.trans_le h₁.2
  have hY := norm_wulffField_le hR hl hh hc hb ht hreg hx hx₀
  have hDY := norm_fderiv_wulffField_sub_id_le hR hl hB hh hc hb ht hreg hx hx₀
  have hgm : ‖G x n‖ ≤ U := (Real.norm_of_nonneg hgn.le).trans_le h₁.2
  have hgrad : ‖gradient (G x) n‖ ≤ B := by
    rw [norm_gradient_eq]
    exact (hreg _ hx _ hn).2.1
  have hdiff := (fiber_smooth (hc _ hx _ (nonzero_unit hn))).differentiableAt (by norm_num)
  have herr := (norm_contraction_le hn hgm hgrad _).trans
    (mul_le_mul_of_nonneg_left hDY (by positivity))
  rw [contraction_sub, anisotropicContraction_id (hh _ hx) hdiff, Real.norm_eq_abs] at herr
  have hX := ((fderiv ℝ (fun y => G y n) x).le_opNorm (wulffField G x)).trans
    (mul_le_mul (hreg _ hx _ hn).1 hY (norm_nonneg _) hB.le)
  rw [Real.norm_eq_abs] at hX
  rw [firstVariationDensity_eq_contraction]
  exact variation_arithmetic (D := D) hl hU hB (by unfold D; positivity) hs h₁.1 hX herr

/-- The constants in the first variation and cutoff estimates can be chosen
before both the position and the plane. The sublevel stays inside the chart. -/
theorem wulffField_bounds :
    let c := min ((l / 2) ^ 2 / 2) (l / 2 / U)
    let D := B + B * U * ((1 + U / l) / l) + l⁻¹ * B * U
    let C := (B ^ 2 + (3 * U + B) * D) / l
    let δ := c / 2
    let t₀ := min (R / U) (c / 4 * l / (B * U))
    0 ≤ C ∧ 0 < δ ∧ δ < 2 ∧ 0 < t₀ ∧
      ∀ x : E, 0 < wulffGauge (G 0) x → wulffGauge (G 0) x < t₀ →
        x ∈ ball (0 : E) R ∧ x ≠ 0 ∧ ∀ n : E, ‖n‖ = 1 →
          let T := anisotropicContraction G x n
            ((fderiv ℝ (wulffGauge (G 0)) x).smulRight (wulffField G x))
          0 ≤ T ∧ T ≤ (2 - δ) * wulffGauge (G 0) x * G x n ∧
          (2 - C * wulffGauge (G 0) x) * G x n ≤ firstVariationDensity G (wulffField G) x n := by
  intro c D C δ t₀
  have h₀ : (0 : E) ∈ ball 0 R := mem_ball_self hR
  have h₁ := hb _ h₀ _ ((b₃).orthonormal.1 0)
  have hU := hl.trans_le (h₁.1.trans h₁.2)
  have hcp : 0 < c ∧ c ≤ 1 :=
    slab_constant (half_pos hl) ((half_le_self hl.le).trans (h₁.1.trans h₁.2))
  have hpos := hcp.1
  refine ⟨by unfold C D; positivity, half_pos hpos, by unfold δ; linarith only [hcp.2],
    by unfold t₀; positivity, ?_⟩
  intro x hs hx
  have hc₂ (z) (hz : z ≠ 0) : ContDiffAt ℝ 2 (G 0) z :=
    (fiber_smooth (hc _ h₀ z hz)).of_le (by norm_num)
  have hcomp := wulffGauge_comparable hl hc₂ (hb _ h₀) x
  have hball : x ∈ ball (0 : E) R := by
    rw [mem_ball, dist_zero_right]
    exact (div_lt_div_iff_of_pos_right hU).mp
      (hcomp.1.trans_lt (hx.trans_le (min_le_left _ _)))
  have hx₀ : x ≠ 0 := by
    have h := hs.trans_le hcomp.2
    rintro rfl
    rw [norm_zero, zero_div] at h
    exact h.false
  have hsmall : B * (wulffGauge (G 0) x * U) ≤ c / 4 * l := by
    rw [← mul_assoc, mul_comm B, mul_assoc]
    exact (le_div_iff₀ (mul_pos hB hU)).mp (hx.le.trans (min_le_right _ _))
  refine ⟨hball, hx₀, fun n hn => ?_⟩
  have hcut := wulffField_cutoff_bounds hR hl hB hh hc hb ht hreg hball hx₀ hn hsmall
  exact ⟨hcut.1, hcut.2,
    le_firstVariationDensity_wulffField hR hl hB hh hc hb ht hreg hball hx₀ hn⟩

end RemovableSingularityLean.RemovalCriteria
