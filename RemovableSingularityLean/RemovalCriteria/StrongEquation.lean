/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.FlowRegularity
public import RemovableSingularityLean.FiniteGenus.MovingNormal
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise stationarity on a Euclidean surface

§2. Test the first variation with a scalar
multiple of the Cahn–Hoffman field. Euler's identity cancels every
derivative of the scalar cutoff and leaves the divergence of that field.
Localize at a point of the surface, then compute the divergence in a
normal graph chart with the convention A = Dν.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology MeasureTheory Metric Set InnerProductSpace FiniteGenus ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace Manifold

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "B" => ball (0 : E) 1
local notation "P₀" => B \ {(0 : E)}

variable {S : Set E} {x n : E} {G : E → E → ℝ} {N Y : E → E} {f : E → ℝ}
variable {φ ν : Plane → E} {l : ℝ}

/-- The anisotropic normal associated with a local normal field. -/
@[expose] noncomputable def cahnHoffman (G : E → E → ℝ) (N : E → E) (x : E) : E :=
  gradient (G x) (N x)

/-- Ambient divergence in the same frame as the first variation. -/
@[expose] noncomputable def ambientDiv (Y : E → E) (x : E) : ℝ :=
  ∑ i, ⟪b₃ i, fderiv ℝ Y x (b₃ i)⟫

private theorem normal_derivative_smooth
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, n)) :
    ContDiffAt ℝ 1 (Function.uncurry fun y => gradient (G y)) (x, n) := by
  have ha : ContDiffAt ℝ 2 (fun p : (E × E) × E => (p.1.1, p.2)) ((x, n), n) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have h : ContDiffAt ℝ 2 (Function.uncurry fun p : E × E => G p.1) ((x, n), n) :=
    hg.comp (f := fun p : (E × E) × E => (p.1.1, p.2)) ((x, n), n) ha
  have hd : ContDiffAt ℝ 1 (fun p : E × E => fderiv ℝ (G p.1) p.2) (x, n) :=
    h.fderiv contDiffAt_snd (by norm_num)
  exact (toDual ℝ E).symm.contDiff.contDiffAt.comp _ hd

private theorem gradient_smooth (hc : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (gradient f) x :=
  (toDual ℝ E).symm.contDiff.contDiffAt.comp x (hc.fderiv_right (by norm_num))

private theorem fiber_smooth_two (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, n)) :
    ContDiffAt ℝ 2 (G x) n :=
  hg.comp (f := fun z => (x, z)) n (contDiffAt_const.prodMk contDiffAt_id)

private theorem cahnHoffman_smooth
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, N x))
    (hN : ContDiffAt ℝ 1 N x) : ContDiffAt ℝ 1 (cahnHoffman G N) x :=
  (normal_derivative_smooth hg).comp (f := fun y => (y, N y)) x (contDiffAt_id.prodMk hN)

private theorem ambientDiv_continuousAt (hc : ContDiffAt ℝ 1 Y x) :
    ContinuousAt (ambientDiv Y) x := by
  have h (i : Fin 3) : ContinuousAt (fun y => ⟪b₃ i, fderiv ℝ Y y (b₃ i)⟫) x :=
    continuousAt_const.inner
      (((hc.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const)
  unfold ambientDiv
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem total_derivative_split {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E → E → V} (hd : DifferentiableAt ℝ (Function.uncurry F) (x, N x))
    (hN : DifferentiableAt ℝ N x) (v : E) :
    fderiv ℝ (fun y => F y (N y)) x v =
      fderiv ℝ (fun y => F y (N x)) x v + fderiv ℝ (F x) (N x) (fderiv ℝ N x v) := by
  have h := hd.hasFDerivAt.comp (f := fun y => (y, N y)) x
    ((hasFDerivAt_id x).prodMk hN.hasFDerivAt)
  have h₁ := hd.hasFDerivAt.comp (g := Function.uncurry F) x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (N x))
  have h₂ := hd.hasFDerivAt.comp (g := Function.uncurry F) (N x)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (N x))
  change fderiv ℝ (Function.uncurry F ∘ fun y => (y, N y)) x v =
    fderiv ℝ (Function.uncurry F ∘ fun y => (y, N x)) x v +
      fderiv ℝ (Function.uncurry F ∘ fun z => (x, z)) (N x) (fderiv ℝ N x v)
  rw [h.fderiv, h₁.fderiv, h₂.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  rfl

private theorem euler_value (hh : ∀ (z : E) (t : ℝ), f (t • z) = |t| * f z)
    (hc : ContDiffAt ℝ 2 f n) : ⟪n, gradient f n⟫ = f n := by
  rw [real_inner_comm (gradient f n), inner_gradient_left]
  have h := (hc.differentiableAt (by norm_num)).hasFDerivAt.apply_self_eq_smul_of_eventuallyEq
    (hasDerivAt_id' (1 : ℝ))
  rw [one_smul] at h
  apply h
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  rw [hh, abs_of_pos ht, smul_eq_mul]

/-- Differentiating Euler's identity also cancels the derivative of N.
This holds for every smooth local extension away from the zero section. -/
theorem cahnHoffman_derivative
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, N x))
    (hN : ContDiffAt ℝ 1 N x) (v : E) :
    ⟪N x, fderiv ℝ (cahnHoffman G N) x v⟫ = fderiv ℝ (fun y => G y (N x)) x v := by
  have hu : ContinuousAt (fun y => (y, N y)) x := continuousAt_id.prodMk hN.continuousAt
  have he : (fun y => ⟪N y, cahnHoffman G N y⟫) =ᶠ[𝓝 x] fun y => G y (N y) := by
    filter_upwards [hh, hu.eventually (hg.eventually (by norm_num))] with y hy hy'
    exact euler_value hy (fiber_smooth_two hy')
  have hd := hN.differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.inner ℝ
    ((cahnHoffman_smooth hg hN).differentiableAt one_ne_zero).hasFDerivAt
  have h' := DFunLike.congr_fun (h.fderiv.symm.trans he.fderiv_eq) v
  rw [total_derivative_split (hg.differentiableAt (by norm_num)) hd v] at h'
  change ⟪N x, fderiv ℝ (cahnHoffman G N) x v⟫ +
    ⟪fderiv ℝ N x v, gradient (G x) (N x)⟫ = _ at h'
  rw [real_inner_comm (gradient (G x) (N x)), inner_gradient_left] at h'
  exact add_right_cancel h'

private theorem contraction_cahnHoffman
    (hh : ∀ (z : E) (t : ℝ), G x (t • z) = |t| * G x z)
    (hg : ContDiffAt ℝ 2 (G x) n) (L : E →L[ℝ] ℝ) :
    anisotropicContraction G x n (L.smulRight (gradient (G x) n)) = 0 := by
  let v := gradient (G x) n
  have he : ∑ i, ⟪b₃ i, (L.smulRight v) (b₃ i)⟫ = L v := by
    conv => rhs; rw [← (b₃).sum_repr' v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, real_inner_smul_right, map_smul, smul_eq_mul, mul_comm]
  rw [anisotropicContraction, he, ContinuousLinearMap.smulRight_apply, real_inner_smul_right,
    euler_value hh hg, mul_comm]
  exact sub_self _

/-- The first variation of a cutoff times the anisotropic normal has no
derivatives of the cutoff. The measure density is exactly G times divergence. -/
theorem firstVariationDensity_cahnHoffman
    (hh : ∀ᶠ y in 𝓝 x, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, N x))
    (hN : ContDiffAt ℝ 1 N x) (hf : DifferentiableAt ℝ f x) :
    firstVariationDensity G (f • cahnHoffman G N) x (N x) =
      f x * (G x (N x) * ambientDiv (cahnHoffman G N) x) := by
  rw [firstVariationDensity_smul hf ((cahnHoffman_smooth hg hN).differentiableAt one_ne_zero),
    show cahnHoffman G N x = gradient (G x) (N x) from rfl,
    contraction_cahnHoffman hh.self_of_nhds (fiber_smooth_two hg), add_zero,
    firstVariationDensity_eq_contraction, anisotropicContraction,
    cahnHoffman_derivative hh hg hN, ambientDiv]
  change f x * (fderiv ℝ (fun y => G y (N x)) x (gradient (G x) (N x)) +
    (_ - _)) = _
  ring

private theorem gradient_derivative_pair (hc : ContDiffAt ℝ 2 f x) (v w : E) :
    ⟪fderiv ℝ (gradient f) x v, w⟫ = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd := ((gradient_smooth hc).differentiableAt one_ne_zero).hasFDerivAt
  have ht := (toDual ℝ E).toContinuousLinearEquiv.hasFDerivAt.comp x hd
  have h : (toDual ℝ E).toContinuousLinearEquiv ∘ gradient f = fderiv ℝ f :=
    toDual_comp_gradient
  rw [h] at ht
  rw [ht.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- Split the divergence of the Cahn–Hoffman field of a defining function into the mixed trace and the vertical Hessian term. -/
theorem cahnHoffman_gradient_div
    (hg : ContDiffAt ℝ 2 (Function.uncurry G) (x, gradient f x))
    (hf : ContDiffAt ℝ 2 f x) :
    ambientDiv (cahnHoffman G (gradient f)) x = mixedNormalTrace G x (gradient f x) +
      ambientPair (fderiv ℝ (fderiv ℝ (G x)) (gradient f x)) (fderiv ℝ (fderiv ℝ f) x) := by
  have hh (v : E) := total_derivative_split
    ((normal_derivative_smooth hg).differentiableAt one_ne_zero)
    ((gradient_smooth hf).differentiableAt one_ne_zero) v
  unfold ambientDiv cahnHoffman mixedNormalTrace ambientPair
  simp only [hh, inner_add_right, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (fderiv ℝ (gradient (G x)) _ _),
    gradient_derivative_pair (fiber_smooth_two hg)]
  conv => lhs; rw [← (b₃).sum_repr' (fderiv ℝ (gradient f) x (b₃ i)), map_sum,
    sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul, mul_comm,
    real_inner_comm (fderiv ℝ (gradient f) x (b₃ i)), gradient_derivative_pair hf]

/-- Every neighborhood of a point in a normal chart has positive normalized
surface area. This uses the Lipschitz projection to the parameter plane. -/
theorem surfaceMeasure_inter_pos_of_normal_chart
    (h : normal_chart S x n φ) {U : Set E} (hu : U ∈ 𝓝 x) :
    0 < surfaceMeasure E (S ∩ U) := by
  obtain ⟨_, h₀, hc, hm, ⟨Q, hq, _⟩, _⟩ := h
  have hφ : Tendsto φ (𝓝 0) (𝓝 x) := by
    simpa only [h₀] using hc.continuousAt.tendsto
  have him : Q '' (S ∩ U) ∈ 𝓝 (Q x) := by
    have ht : Tendsto (fun z => z - Q x) (𝓝 (Q x)) (𝓝 0) := by
      simpa only [sub_self] using
        (show Continuous (fun z => z - Q x) from continuous_id.sub continuous_const).tendsto (Q x)
    change ∀ᶠ z in 𝓝 (Q x), z ∈ Q '' (S ∩ U)
    filter_upwards [ht.eventually hm, ht.eventually (hφ.eventually (eventually_mem_set.mpr hu)),
      ht.eventually hq] with z hz hz' he
    refine ⟨φ (z - Q x), ⟨hz, hz'⟩, ?_⟩
    rw [map_sub] at he
    exact sub_left_inj.mp he
  let _ : (μH[2] : Measure Plane).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure («E» := Plane))
  have hp := Measure.measure_pos_of_mem_nhds (μH[2] : Measure Plane) him
  have hl := Q.lipschitzWith.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (S ∩ U)
  have hn : (μH[2] : Measure E) (S ∩ U) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hl
    exact (not_lt_of_ge hl) hp
  rw [surfaceMeasure, smul_apply, smul_eq_mul]
  exact (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) hn).bot_lt

private theorem exists_defining_function (h : normal_chart S x n φ) (hs : embedded_surface S) :
    ∃ f : E → ℝ, ContDiffAt ℝ 2 f x ∧ gradient f x = n ∧
      ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0 := by
  have h₀ := h.2.1
  have hc := h.2.2.1
  have hm := h.2.2.2.1
  obtain ⟨f, hf, hd, he⟩ := hs x (h₀ ▸ hm.self_of_nhds)
  have hc' : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf
  have hne : gradient f x ≠ 0 := by
    intro hz
    apply hd
    rw [mfderiv_eq_fderiv, ← toDual_gradient, hz, map_zero]
    ext v
    rfl
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := by
    simpa only [h₀] using hc.continuousAt.tendsto
  have hzero : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 :=
    (hm.and (ht.eventually he)).mono fun _ hz => hz.2.mp hz.1
  have hdf : DifferentiableAt ℝ f (φ 0) := by rw [h₀]; exact hc'.differentiableAt (by norm_num)
  have hz : fderiv ℝ (f ∘ φ) 0 = 0 := by rw [hzero.fderiv_eq, fderiv_const_apply]
  rw [fderiv_comp _ hdf (hc.differentiableAt (by norm_num)), h₀] at hz
  have horth (v : Plane) : ⟪NormedSpace.normalize (gradient f x), fderiv ℝ φ 0 v⟫ = 0 := by
    rw [NormedSpace.normalize, real_inner_smul_left, inner_gradient_left]
    have h' : fderiv ℝ f x (fderiv ℝ φ 0 v) = 0 := DFunLike.congr_fun hz v
    rw [h', mul_zero]
  have hv : ∃ t : ℝ, t ≠ 0 ∧ t • gradient f x = n := by
    have hu := inv_ne_zero (norm_ne_zero_iff.mpr hne)
    rcases h.unit_normal_sign (NormedSpace.norm_normalize hne) horth with hv | hv
    · exact ⟨_, hu, hv⟩
    · exact ⟨_, neg_ne_zero.mpr hu, (neg_smul _ _).trans ((congrArg Neg.neg hv).trans (neg_neg n))⟩
  obtain ⟨t, htn, htg⟩ := hv
  refine ⟨t • f, hc'.const_smul t, ?_, ?_⟩
  · rw [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
    exact htg
  · filter_upwards [he] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right htn]

private theorem normalized_level_normal (hc : ContDiffAt ℝ 2 f x)
    (hne : gradient f x ≠ 0) (he : ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) :
    ContDiffAt ℝ 1 (NormedSpace.normalize ∘ gradient f) x ∧
      euclideanUnitNormal S x (NormedSpace.normalize (gradient f x)) := by
  refine ⟨(((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul
    contDiffAt_id).comp x (gradient_smooth hc), NormedSpace.norm_normalize hne, f,
    ⟨contMDiffAt_iff_contDiffAt.mpr (hc.of_le (by norm_num)), ?_, he⟩, ?_⟩
  · intro hz
    rw [mfderiv_eq_fderiv] at hz
    apply hne
    have hz' : fderiv ℝ f x = 0 := by ext v; exact DFunLike.congr_fun hz v
    rw [gradient, hz', map_zero]
  · intro v hv
    rw [NormedSpace.normalize, real_inner_smul_left, inner_gradient_left, hv, mul_zero]

private theorem gradient_normalize (hh : ∀ (z : E) (t : ℝ), f (t • z) = |t| * f z)
    (hn : n ≠ 0) : gradient f (NormedSpace.normalize n) = gradient f n := by
  let t := ‖n‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hn)
  have he : (fun y => f (t • y)) = t • f := by
    funext y
    rw [hh, abs_of_pos ht]
    rfl
  apply (toDual ℝ E).injective
  rw [toDual_gradient, toDual_gradient, NormedSpace.normalize]
  apply (smul_right_inj ht.ne').mp
  rw [← fderiv_comp_smul, he, fderiv_const_smul_field, Pi.smul_apply]

private theorem measurable_normal_agree {W : Set E} (hs : embedded_surface S)
    (ho : IsOpen W) (hc : ∀ y ∈ W, ContDiffAt ℝ 1 N y)
    (hn : ∀ y ∈ W, euclideanUnitNormal S y (N y)) :
    ∃ m : E → E, Measurable m ∧ (∀ y ∈ S, euclideanUnitNormal S y (m y)) ∧ EqOn m N W := by
  classical
  obtain ⟨m, hm, _, hv⟩ := exists_measurable_unit_normal hs
  have hc' : ContinuousOn N W :=
    fun y hy => (hc y hy).continuousAt.continuousWithinAt
  have he := hc'.measurable_piecewise (g := fun _ => 0) continuousOn_const ho.measurableSet
  let m' := W.piecewise (W.piecewise N (fun _ => 0)) m
  have hw : EqOn m' N W := by
    intro y hy
    simp only [m', piecewise_eq_of_mem _ _ _ hy]
  refine ⟨m', he.piecewise ho.measurableSet hm, ?_, hw⟩
  intro y hy
  by_cases hy' : y ∈ W
  · rw [hw hy']
    exact hn _ hy'
  · rw [show m' y = m y from piecewise_eq_of_notMem _ _ _ hy']
    exact hv _ hy

private theorem field_zero_off_support {Y : E → E} (hx : x ∉ tsupport Y) (G : E → E → ℝ)
    (n : E) : firstVariationDensity G Y x n = 0 := by
  have h : Y =ᶠ[𝓝 x] fun _ => (0 : E) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [firstVariationDensity_eq_contraction, h.eq_of_nhds, h.fderiv_eq, map_zero,
    fderiv_const_apply]
  simp only [anisotropicContraction, zero_apply, inner_zero_right,
    Finset.sum_const_zero, mul_zero, sub_zero, add_zero]

variable (hl : 0 < l) (hb : ∀ y ∈ B, ∀ n : E, ‖n‖ = 1 → l ≤ G y n)
    (hh : ∀ y ∈ B, ∀ (z : E) (t : ℝ), G y (t • z) = |t| * G y z)
    (hg : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry G) (y, z))
    (hs : embedded_surface S) (hstat : stationary (N := E) G S P₀)

include hl hb hh hg hs hstat

/-- Localization for an arbitrary scalar compactly supported C¹ function.
The ambient field only needs local regularity on the chosen open set. -/
theorem cahnHoffman_integral_eq_zero {W : Set E} (ho : IsOpen W) (hw : W ⊆ P₀)
    (hc : ∀ y ∈ W, ContDiffAt ℝ 1 N y) (hn : ∀ y ∈ W, euclideanUnitNormal S y (N y))
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) (hf' : tsupport f ⊆ W) :
    let H := fun y => f y * (G y (N y) * ambientDiv (cahnHoffman G N) y)
    Integrable H ((surfaceMeasure E).restrict S) ∧ (∫ y in S, H y ∂(surfaceMeasure E)) = 0 := by
  obtain ⟨m, hm, hv, hmw⟩ := measurable_normal_agree hs ho hc hn
  let X := f • cahnHoffman G N
  have hXW : tsupport X ⊆ W :=
    (tsupport_smul_subset_left f (cahnHoffman G N)).trans hf'
  have hG (y) (hy : y ∈ W) :=
    hg y (hw hy).1 _ (norm_ne_zero_iff.mp ((hn _ hy).1.trans_ne one_ne_zero))
  have hX : ContDiff ℝ 1 X := by
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases hy : y ∈ W
    · exact hf.contDiffAt.smul (cahnHoffman_smooth (hG _ hy) (hc _ hy))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hXW h)))
  have he : (fun y => firstVariationDensity G X y (m y)) =
      fun y => f y * (G y (N y) * ambientDiv (cahnHoffman G N) y) := by
    funext y
    by_cases hy : y ∈ W
    · rw [hmw hy]
      exact firstVariationDensity_cahnHoffman
        (eventually_of_mem (isOpen_ball.mem_nhds (hw hy).1) hh) (hG _ hy) (hc _ hy)
        (hf.differentiable one_ne_zero _)
    · have h' : y ∉ tsupport f := fun h => hy (hf' h)
      have hz : f y = 0 := (notMem_tsupport_iff_eventuallyEq.mp h').eq_of_nhds
      rw [field_zero_off_support (fun h => hy (hXW h)), hz, zero_mul]
  have h := euclidean_punctured_firstVariation hl hb hh
    (fun y hy z hz => (hg y hy z hz).of_le (by norm_num)) hm hv hstat hs X hX
    hk.smul_right (hXW.trans hw)
  rw [he] at h
  exact h

/-- The extension of a unit normal to a neighborhood has no prescribed
derivative off the surface. The divergence nevertheless vanishes at x. -/
private theorem cahnHoffman_div_off_zero (h : normal_chart S x n φ) (hx : x ∈ P₀)
    (hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 N y ∧ euclideanUnitNormal S y (N y)) :
    ambientDiv (cahnHoffman G N) x = 0 := by
  classical
  by_contra hne
  let c := ambientDiv (cahnHoffman G N) x
  have hc : ContinuousAt (ambientDiv (cahnHoffman G N)) x :=
    ambientDiv_continuousAt (cahnHoffman_smooth
      (hg _ hx.1 _ (norm_ne_zero_iff.mp (hn.self_of_nhds.2.1.trans_ne one_ne_zero)))
      hn.self_of_nhds.1)
  have hc' : ContinuousAt (fun y => c * ambientDiv (cahnHoffman G N) y) x :=
    continuousAt_const.mul hc
  have hpos : ∀ᶠ y in 𝓝 x, 0 < c * ambientDiv (cahnHoffman G N) y :=
    hc'.eventually (lt_mem_nhds (mul_self_pos.mpr hne))
  have hx' : ∀ᶠ y in 𝓝 x, y ∈ P₀ :=
    (isOpen_ball.sdiff isClosed_singleton).mem_nhds hx
  obtain ⟨W, hw, ho, hwx⟩ := _root_.mem_nhds_iff.mp (hx'.and (hn.and hpos))
  obtain ⟨r, hr, hW⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hwx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ := fun y => c * b y
  have hψ : ContDiff ℝ 1 ψ := contDiff_const.mul (b.contDiff (n := 1))
  have hk : HasCompactSupport ψ := b.hasCompactSupport.mul_left
  have hb' : tsupport (b : E → ℝ) ⊆ W := by rw [b.tsupport_eq]; exact hW
  have hψ' : tsupport ψ ⊆ W :=
    (tsupport_mul_subset_right (f := fun _ => c) (g := (b : E → ℝ))).trans hb'
  obtain ⟨hi, he⟩ := cahnHoffman_integral_eq_zero hl hb hh hg hs hstat ho
    (fun _ hy => (hw hy).1) (fun _ hy => (hw hy).2.1.1) (fun _ hy => (hw hy).2.1.2)
    hψ hk hψ'
  let H := fun y => ψ y * (G y (N y) * ambientDiv (cahnHoffman G N) y)
  have hH (y : E) : H y = b y * (G y (N y) * (c * ambientDiv (cahnHoffman G N) y)) := by
    unfold H ψ
    ring
  have hH' (y) (hy : y ∈ W) :
      0 < G y (N y) * (c * ambientDiv (cahnHoffman G N) y) :=
    mul_pos (hl.trans_le (hb _ (hw hy).1.1 _ (hw hy).2.1.2.1)) (hw hy).2.2
  have hnon : 0 ≤ H := by
    intro y
    change 0 ≤ H y
    by_cases hy : y ∈ W
    · rw [hH]
      exact mul_nonneg b.nonneg (hH' _ hy).le
    · have h' : y ∉ tsupport ψ := fun h => hy (hψ' h)
      have hz : ψ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp h').eq_of_nhds
      rw [show H y = ψ y * _ from rfl, hz, zero_mul]
  have hsup : ball x r ⊆ Function.support H := by
    intro y hy
    refine ne_of_gt ?_
    rw [hH]
    exact mul_pos (b.pos_of_mem_ball hy) (hH' _ (hW (ball_subset_closedBall hy)))
  have hp := surfaceMeasure_inter_pos_of_normal_chart h (ball_mem_nhds x hr)
  have hm : 0 < (surfaceMeasure E).restrict S (ball x r) := by
    rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_comm]
    exact hp
  exact ((integral_pos_iff_support_of_nonneg hnon hi).mpr
    (hm.trans_le (measure_mono hsup))).ne he.symm

/-- If the surface is already regular at the center, the equation holds
there by continuity, even with stationarity tested away from the center. -/
theorem cahnHoffman_div_eq_zero (h : normal_chart S x n φ) (hx : x ∈ B)
    (hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 N y ∧ euclideanUnitNormal S y (N y)) :
    ambientDiv (cahnHoffman G N) x = 0 := by
  by_cases hx₀ : x ≠ 0
  · exact cahnHoffman_div_off_zero hl hb hh hg hs hstat h ⟨hx, hx₀⟩ hn
  have hx' := not_ne_iff.mp hx₀
  by_contra hne
  have hc : ContinuousAt (ambientDiv (cahnHoffman G N)) x :=
    ambientDiv_continuousAt (cahnHoffman_smooth
      (hg _ hx _ (norm_ne_zero_iff.mp (hn.self_of_nhds.2.1.trans_ne one_ne_zero)))
      hn.self_of_nhds.1)
  obtain ⟨_, h₀, hφ, hm, ⟨Q, hq, _⟩, _⟩ := h
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := by simpa only [h₀] using hφ.continuousAt.tendsto
  have hu : ∀ᶠ y in 𝓝 x, y ∈ B := isOpen_ball.mem_nhds hx
  have hp := hm.and (hq.and (ht.eventually
    (hu.and (hn.eventually_nhds.and (hc.eventually_ne hne)))))
  obtain ⟨a, ⟨ha, he, hb', hn', hd⟩, ha'⟩ :=
    ((hp.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := ({0} : Set Plane)ᶜ))).exists
  have hx'' : φ a ≠ 0 := by
    intro hz
    rw [hx', hz, sub_self, map_zero] at he
    exact ha' he.symm
  obtain ⟨m, ψ, hψ⟩ := exists_normal_chart hs ha
  exact hd (cahnHoffman_div_off_zero hl hb hh hg hs hstat hψ ⟨hb', hx''⟩ hn')

/-- The Cahn–Hoffman equation with the unnormalized gradient of a
local defining function. This keeps the graph area vector intact. -/
theorem cahnHoffman_div_of_defining_function (h : normal_chart S x n φ) (hx : x ∈ B)
    (hf : ContDiffAt ℝ 2 f x) (hne : gradient f x ≠ 0)
    (hfS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) :
    ambientDiv (cahnHoffman G (gradient f)) x = 0 := by
  have hn' := (gradient_smooth hf).continuousAt.eventually_ne hne
  have hnN := ((hf.eventually (by norm_num)).and (hn'.and hfS.eventually_nhds)).mono
    fun _ hy => normalized_level_normal hy.1 hy.2.1 hy.2.2
  have hd := cahnHoffman_div_eq_zero hl hb hh hg hs hstat h hx hnN
  have hY : cahnHoffman G (NormedSpace.normalize ∘ gradient f) =ᶠ[𝓝 x]
      cahnHoffman G (gradient f) := by
    filter_upwards [isOpen_ball.mem_nhds hx, hn'] with y hy hy'
    exact gradient_normalize (hh y hy) hy'
  rw [ambientDiv, ← hY.fderiv_eq]
  exact hd

/-- The stationary equation in an orthonormal frame. It can be applied
directly to the normal second derivatives used in the contact test. -/
theorem stationary_trace_of_normal_chart (h : normal_chart S x n φ) (hx : x ∈ B)
    (b : Fin 2 → Plane) {e : Fin 2 → E} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (he : Orthonormal ℝ e) (hframe : ∀ i, fderiv ℝ φ 0 (b i) = e i)
    (hA : ∀ i j, fderiv ℝ (fderiv ℝ φ) 0 (b i) (b j) = (-A i j) • n) :
    (frameHessian (G x) n e * A).trace = -mixedNormalTrace G x n := by
  obtain ⟨f, hf, hfn, hfS⟩ := exists_defining_function h hs
  have hn := h.1
  have h₀ := h.2.1
  have hφ := h.2.2.1
  have hne : gradient f x ≠ 0 := by
    rw [hfn]
    exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hd' := cahnHoffman_div_of_defining_function hl hb hh hg hs hstat h hx hf hne hfS
  have hG := hg _ hx _ hne
  rw [cahnHoffman_gradient_div hG hf, hfn] at hd'
  have ht (i : Fin 2) : ⟪n, e i⟫ = 0 := by
    obtain ⟨j, hj, hj'⟩ := h.2.2.2.2.2.1
    exact (hj' _).mpr ⟨b i, (hj _).symm.trans (hframe _)⟩
  have hu : fderiv ℝ f x n = 1 := by
    rw [← inner_gradient_left, hfn, real_inner_self_eq_norm_sq, hn, one_pow]
  have hT : Tendsto φ (𝓝 0) (𝓝 x) := by
    simpa only [h₀] using hφ.continuousAt.tendsto
  have hz : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 :=
    (h.2.2.2.1.and (hT.eventually hfS)).mono fun _ hy => hy.2.mp hy.1
  have hz' : fderiv ℝ (fderiv ℝ (f ∘ φ)) 0 = 0 := by
    rw [hz.fderiv.fderiv_eq, fderiv_fun_const, fderiv_zero, Pi.zero_apply]
  have hA' : frameHessian f x e = A := by
    ext i j
    have hu' := hessian_comp_eq_surfaceFrameHessian b hφ h₀ hf hframe hA i j
    rw [hz', zero_apply, zero_apply, surfaceFrameHessian, hu, one_smul,
      Matrix.sub_apply] at hu'
    exact sub_eq_zero.mp hu'.symm
  rw [hfn] at hG
  rw [ambientPair_eq_trace he hn ht (hh _ hx) (fiber_smooth_two hG), hA'] at hd'
  exact eq_neg_of_add_eq_zero_right hd'

/-- The same equation with the entries of A given by Dν in the chosen
normal graph. The sign of ν is prescribed only at the chart center. -/
theorem stationary_trace_of_moving_normal (h : normal_chart S x n φ) (hx : x ∈ B)
    (hν : ν 0 = n) (hd : DifferentiableAt ℝ ν 0)
    (ht : ∀ᶠ y in 𝓝 0, ∀ v, ⟪ν y, fderiv ℝ φ y v⟫ = 0)
    (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    (frameHessian (G x) n (fderiv ℝ φ 0 ∘ b) *
      Matrix.of fun i j => ⟪fderiv ℝ ν 0 (b i), fderiv ℝ φ 0 (b j)⟫).trace =
        -mixedNormalTrace G x n := by
  have he : Orthonormal ℝ (fderiv ℝ φ 0 ∘ b) := by
    obtain ⟨i, hi, _⟩ := h.2.2.2.2.2.1
    have h' : fderiv ℝ φ 0 ∘ b = i ∘ b := funext fun _ => hi _
    rw [h']
    exact b.orthonormal.comp_linearIsometry i
  exact stationary_trace_of_normal_chart hl hb hh hg hs hstat h hx b he (fun _ => rfl)
    (fun _ _ => h.shape_identity hν hd ht _ _)

/-- The operator of the leaf comparison vanishes on an actual stationary
level surface. The defining function need only be constant on the surface
near the point under consideration. -/
theorem leafOperator_eq_zero_of_stationary_level (hx : x ∈ S) (hx' : x ∈ B)
    (hf : ContDiffAt ℝ 2 f x) (hreg : gradient f x ≠ 0)
    (hlevel : ∀ᶠ y in 𝓝 x, y ∈ S → f y = f x) :
    leafOperator G f x (leafNormal f x) = 0 := by
  obtain ⟨n, φ, h⟩ := exists_normal_chart hs hx
  have h₀ := h.2.1
  have hφ := h.2.2.1
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := by
    simpa only [h₀] using hφ.continuousAt.tendsto
  have hz : f ∘ φ =ᶠ[𝓝 0] fun _ => f x :=
    (h.2.2.2.1.and (ht.eventually hlevel)).mono fun _ hy => hy.2 hy.1
  have hd : DifferentiableAt ℝ f (φ 0) := by rw [h₀]; exact hf.differentiableAt (by norm_num)
  have hz' : fderiv ℝ (f ∘ φ) 0 = 0 := by rw [hz.fderiv_eq, fderiv_const_apply]
  rw [fderiv_comp _ hd (hφ.differentiableAt (by norm_num)), h₀] at hz'
  have hu : ‖leafNormal f x‖ = 1 := NormedSpace.norm_normalize hreg
  have horth (v : Plane) : ⟪leafNormal f x, fderiv ℝ φ 0 v⟫ = 0 := by
    rw [leafNormal, real_inner_smul_left, inner_gradient_left]
    have he : fderiv ℝ f x (fderiv ℝ φ 0 v) = 0 := DFunLike.congr_fun hz' v
    rw [he, mul_zero]
  have h' : normal_chart S x (leafNormal f x) φ := by
    rcases h.unit_normal_sign hu horth with he | he
    · rw [he]
      exact h
    · rw [he]
      exact h.neg
  obtain ⟨b, e, A, he, ht', hframe, hA⟩ := h'.frame
  have hj := stationary_trace_of_normal_chart hl hb hh hg hs hstat h' hx' b he hframe hA
  have hG := fiber_smooth_two (hg _ hx' _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)))
  have hz'' : fderiv ℝ (fderiv ℝ (f ∘ φ)) 0 = 0 := by
    rw [hz.fderiv.fderiv_eq, fderiv_fun_const, fderiv_zero, Pi.zero_apply]
  have hS : surfaceFrameHessian f x e (leafNormal f x) A = 0 := by
    ext i j
    rw [← hessian_comp_eq_surfaceFrameHessian b hφ h₀ hf hframe hA, hz'', zero_apply, zero_apply]
    rfl
  rw [leafOperator_eq_trace he hu ht' (hh x hx') hG hj, hS, mul_zero, Matrix.trace_zero]

omit hl hb hh hg hs hstat in
/-- Under spatial dilation, rescale the parameter plane by the same
factor. The frame is unchanged and the second derivative acquires the
factor r. -/
theorem normal_chart_dilate {r : ℝ} (hr : 0 < r) (h : normal_chart S (r • x) n φ) :
    let ψ := fun y : Plane => r⁻¹ • φ (r • y)
    normal_chart ((fun y : E => r • y) ⁻¹' S) x n ψ ∧
    fderiv ℝ ψ 0 = fderiv ℝ φ 0 ∧
    ∀ v w, fderiv ℝ (fderiv ℝ ψ) 0 v w = r • fderiv ℝ (fderiv ℝ φ) 0 v w := by
  intro ψ
  obtain ⟨hn, h₀, hc, hm, ⟨Q, hq, hq'⟩, ⟨i, hi, he⟩, hA⟩ := h
  have ht : Tendsto (fun y : Plane => r • y) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using
      (show Continuous (fun y : Plane => r • y) from continuous_id.const_smul r).tendsto 0
  have hD : fderiv ℝ ψ = fun y => fderiv ℝ φ (r • y) := by
    change fderiv ℝ (r⁻¹ • fun y => φ (r • y)) = _
    rw [fderiv_const_smul_field]
    funext y
    rw [Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ hr.ne']
  have hD₀ : fderiv ℝ ψ 0 = fderiv ℝ φ 0 := by simp only [hD, smul_zero]
  have hD₂ (v w : Plane) :
      fderiv ℝ (fderiv ℝ ψ) 0 v w = r • fderiv ℝ (fderiv ℝ φ) 0 v w := by
    rw [hD, fderiv_comp_smul, smul_zero, smul_apply, smul_apply]
  refine ⟨⟨hn, ?_, ?_, ?_, ⟨Q, ?_, ?_⟩, ⟨i, ?_, he⟩, ?_⟩, hD₀, hD₂⟩
  · rw [show ψ 0 = r⁻¹ • φ (r • (0 : Plane)) from rfl, smul_zero, h₀, inv_smul_smul₀ hr.ne']
  · have hc' : ContDiffAt ℝ 2 φ (r • (0 : Plane)) := by rwa [smul_zero]
    exact (hc'.comp (f := fun y => r • y) 0 (contDiffAt_id.const_smul r)).const_smul _
  · filter_upwards [ht.eventually hm] with y hy
    change r • r⁻¹ • φ (r • y) ∈ S
    rwa [smul_inv_smul₀ hr.ne']
  · filter_upwards [ht.eventually hq] with y hy
    have heq : ψ y - x = r⁻¹ • (φ (r • y) - r • x) := by
      rw [smul_sub, inv_smul_smul₀ hr.ne']
    rw [heq, map_smul, hy, inv_smul_smul₀ hr.ne']
  · have ht' : Tendsto (fun y : E => r • y) (𝓝 x) (𝓝 (r • x)) :=
      (continuous_id.const_smul r).tendsto x
    filter_upwards [ht'.eventually hq'] with y hy hy'
    have h' := hy hy'
    rw [← smul_sub, map_smul] at h'
    change r⁻¹ • φ (r • Q (y - x)) = y
    rw [h', inv_smul_smul₀ hr.ne']
  · rw [hD₀]
    exact hi
  · intro v w
    obtain ⟨t, ht'⟩ := hA v w
    exact ⟨r * t, by rw [hD₂, ht', mul_smul]⟩

/-- The orthonormal chart and stationary frame data needed after shrinking
the surface in the barrier argument. No rescaled stationarity hypothesis
is required. -/
theorem stationary_frame_dilate {r : ℝ} (hr : 0 < r) (hx : r • x ∈ S) (hx' : r • x ∈ B) :
    ∃ (n : E) (ψ : Plane → E) (b : OrthonormalBasis (Fin 2) ℝ Plane)
      (e : Fin 2 → E) (A : Matrix (Fin 2) (Fin 2) ℝ),
      normal_chart ((fun y : E => r • y) ⁻¹' S) x n ψ ∧ Orthonormal ℝ e ∧
      (∀ j, ⟪n, e j⟫ = 0) ∧ (∀ j, fderiv ℝ ψ 0 (b j) = e j) ∧
      (∀ j k, fderiv ℝ (fderiv ℝ ψ) 0 (b j) (b k) = (-A j k) • n) ∧
      (frameHessian (G (r • x)) n e * A).trace =
        -mixedNormalTrace (fun y => G (r • y)) x n := by
  obtain ⟨n, φ, h⟩ := exists_normal_chart hs hx
  obtain ⟨b, e, A, he, ht, hframe, hA⟩ := h.frame
  obtain ⟨hψ, hd, hd₂⟩ := normal_chart_dilate hr h
  have hj := stationary_trace_of_normal_chart hl hb hh hg hs hstat h hx' b he hframe hA
  refine ⟨n, _, b, e, r • A, hψ, he, ht, ?_, ?_, ?_⟩
  · rw [hd]
    exact hframe
  · intro j k
    rw [hd₂, hA, Matrix.smul_apply, smul_eq_mul, ← mul_smul, mul_neg]
  · rw [Matrix.mul_smul, Matrix.trace_smul, hj, mixedNormalTrace_dilate, smul_eq_mul, mul_neg]

end RemovableSingularityLean.RemovalCriteria
