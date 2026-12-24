/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.AnnularCharts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Normal graph charts for the embedded surface

§3. Use orthogonal projection to the tangent plane
as the two local coordinates. The second derivative of the parametrization
is then purely normal, with no regularity requirement on a moving frame.
-/

public section

open Set Filter Topology Submodule
open scoped RealInnerProductSpace ContDiff Manifold

namespace RemovableSingularityLean.FiniteGenus

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem tangent_coordinates {L : E3 →L[ℝ] ℝ} {n : E3} (hn : ‖n‖ = 1)
    (ht : ∀ v, L v = 0 ↔ ⟪n, v⟫ = 0) :
    ∃ (i : Plane →ₗᵢ[ℝ] E3) (Q : E3 →L[ℝ] Plane), Function.Bijective (L.prod Q) ∧
      (∀ a, L (i a) = 0 ∧ Q (i a) = a) ∧ (∀ v, Q v = 0 → ∃ t : ℝ, v = t • n) := by
  let K := (ℝ ∙ n)ᗮ
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn' : n ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  let e : K ≃ₗᵢ[ℝ] Plane := (OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn').repr
  let i := K.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let Q := e.toContinuousLinearEquiv.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  have hQ (v : E3) (hv : Q v = 0) : ∃ t : ℝ, v = t • n := by
    have hz : K.orthogonalProjectionOnto v = 0 := e.injective (hv.trans (map_zero e).symm)
    have hm : v ∈ (ℝ ∙ n)ᗮᗮ := orthogonalProjectionOnto_eq_zero_iff.mp hz
    rw [orthogonal_orthogonal] at hm
    obtain ⟨t, he⟩ := mem_span_singleton.mp hm
    exact ⟨t, he.symm⟩
  have hi (a : Plane) : L (i a) = 0 ∧ Q (i a) = a := by
    refine ⟨(ht _).mpr (mem_orthogonal_singleton_iff_inner_right.mp (e.symm a).property), ?_⟩
    change e (K.orthogonalProjectionOnto (e.symm a : K)) = a
    rw [orthogonalProjectionOnto_mem_subspace_eq_self, e.apply_symm_apply]
  have hinj : Function.Injective (L.prod Q) := by
    intro x y he
    have hv : (L.prod Q) (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hm : ⟪n, x - y⟫ = 0 := (ht _).mp (congrArg Prod.fst hv)
    obtain ⟨t, ht'⟩ := hQ (x - y) (congrArg Prod.snd hv)
    rw [ht', real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hm
    exact sub_eq_zero.mp (ht'.trans (by rw [hm, zero_smul]))
  have hdim : Module.finrank ℝ E3 = Module.finrank ℝ (ℝ × Plane) := by
    simp [E3, Module.finrank_prod]
  exact ⟨i, Q, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L.prod Q).toLinearMap) hdim).mp hinj⟩, hi, hQ⟩

variable {S : Set E3} {x : E3} {f : E3 → ℝ}

private theorem graph_by_projection (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    {Q : E3 →L[ℝ] Plane} (hQ : Function.Bijective ((fderiv ℝ f x).prod Q)) :
    ∃ φ : Plane → E3, φ 0 = x ∧ ContDiffAt ℝ 2 φ 0 ∧
      (∀ᶠ a in 𝓝 0, φ a ∈ S ∧ f (φ a) = 0 ∧ Q (φ a - x) = a) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → φ (Q (y - x)) = y := by
  let F : E3 → ℝ × Plane := fun y => (f y, Q (y - x))
  let A := (LinearEquiv.ofBijective ((fderiv ℝ f x).prod Q).toLinearMap hQ).toContinuousLinearEquiv
  have hc : ContDiffAt ℝ 2 f x := contMDiffAt_iff_contDiffAt.mp hf.1
  have hF : ContDiffAt ℝ 2 F x :=
    hc.prodMk (Q.contDiff.contDiffAt.comp x (f := fun y => y - x)
      (contDiffAt_id.sub contDiffAt_const))
  have hA : HasFDerivAt F (A : E3 →L[ℝ] ℝ × Plane) x :=
    (strict_surface_equation hf).1.hasFDerivAt.prodMk
      (Q.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hstrict := hF.hasStrictFDerivAt hA h2
  let G := hF.localInverse hA h2
  let φ : Plane → E3 := fun a => G (0, a)
  have he : F x = (0, (0 : Plane)) :=
    Prod.ext (hf.2.2.self_of_nhds.mp hx) (by change Q (x - x) = 0; simp)
  have hg : ContDiffAt ℝ 2 G (0, 0) := he ▸ hF.to_localInverse hA h2
  have hφ : ContDiffAt ℝ 2 φ 0 :=
    hg.comp 0 (f := Prod.mk 0) (contDiffAt_const.prodMk contDiffAt_id)
  have hφx : φ 0 = x := by
    unfold φ
    rw [← he]
    exact hF.localInverse_apply_image hA h2
  refine ⟨φ, hφx, hφ, ?_, ?_⟩
  · have hright : ∀ᶠ z in 𝓝 (0, (0 : Plane)), F (G z) = z := he ▸ hstrict.eventually_right_inverse
    have ht := hφ.continuousAt.tendsto
    rw [hφx] at ht
    filter_upwards [ht.eventually hf.2.2,
      (continuous_const.prodMk continuous_id |>.tendsto (0 : Plane)).eventually hright] with a ha ha'
    exact ⟨ha.mpr (congrArg Prod.fst ha'), congrArg Prod.fst ha', congrArg Prod.snd ha'⟩
  · filter_upwards [hf.2.2, hstrict.eventually_left_inverse] with y hy hy' hs
    change G (f y, Q (y - x)) = y at hy'
    rw [hy.mp hs] at hy'
    exact hy'

private theorem projection_derivatives {φ : Plane → E3} {Q : E3 →L[ℝ] Plane}
    (hc : ContDiffAt ℝ 2 φ 0) (he : ∀ᶠ a in 𝓝 0, Q (φ a - x) = a) :
    (∀ v, Q (fderiv ℝ φ 0 v) = v) ∧
    ∀ v w, Q (fderiv ℝ (fderiv ℝ φ) 0 v w) = 0 := by
  have hh (w : Plane) : ∀ᶠ a in 𝓝 0, Q (fderiv ℝ φ a w) = w := by
    filter_upwards [hc.eventually (by norm_num), eventually_eventually_nhds.mpr he] with a ha ha'
    have h := Q.hasFDerivAt.comp a ((ha.differentiableAt (by norm_num)).hasFDerivAt.sub_const x)
    exact DFunLike.congr_fun (h.unique ((hasFDerivAt_id a).congr_of_eventuallyEq ha')) w
  refine ⟨fun v => (hh v).self_of_nhds, fun v w => ?_⟩
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg := Q.hasFDerivAt.comp 0 (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w 0))
  have hz := DFunLike.congr_fun
    (hg.unique ((hasFDerivAt_const w 0).congr_of_eventuallyEq (hh w))) v
  simpa only [ContinuousLinearMap.comp_apply, add_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] using hz

/-- A normal graph chart at x, including its inverse along S. The image
of the differential is precisely the tangent plane. The second derivative
takes values on the normal line. -/
@[expose] def normal_chart (S : Set E3) (x n : E3) (φ : Plane → E3) : Prop :=
  ‖n‖ = 1 ∧ φ 0 = x ∧ ContDiffAt ℝ 2 φ 0 ∧ (∀ᶠ a in 𝓝 0, φ a ∈ S) ∧
  (∃ Q : E3 →L[ℝ] Plane, (∀ᶠ a in 𝓝 0, Q (φ a - x) = a) ∧
    ∀ᶠ y in 𝓝 x, y ∈ S → φ (Q (y - x)) = y) ∧
  (∃ i : Plane →ₗᵢ[ℝ] E3, (∀ a, fderiv ℝ φ 0 a = i a) ∧
    ∀ v, ⟪n, v⟫ = 0 ↔ ∃ a, i a = v) ∧
  ∀ v w, ∃ t : ℝ, fderiv ℝ (fderiv ℝ φ) 0 v w = t • n

/-- Either prescribed unit normal works in the construction. -/
theorem normal_chart_of_equation (hx : x ∈ S) (hf : defines_surface_at 2 f S x)
    {n : E3} (hn : ‖n‖ = 1) (ht : ∀ v, fderiv ℝ f x v = 0 ↔ ⟪n, v⟫ = 0) :
    ∃ φ, normal_chart S x n φ := by
  obtain ⟨i, Q, hQ, hi, hker⟩ := tangent_coordinates hn ht
  obtain ⟨φ, h0, hc, hm, hg⟩ := graph_by_projection hx hf hQ
  have he : ∀ᶠ a in 𝓝 0, Q (φ a - x) = a := hm.mono fun _ h => h.2.2
  obtain ⟨hleft, hz⟩ := projection_derivatives hc he
  refine ⟨φ, hn, h0, hc, hm.mono fun _ h => h.1, ⟨Q, he, hg⟩,
    ⟨i, ?_, ?_⟩, fun v w => hker _ (hz v w)⟩
  · have hd : HasFDerivAt f (fderiv ℝ f x) (φ 0) :=
      h0.symm ▸ (strict_surface_equation hf).1.hasFDerivAt
    have hs := hd.comp 0 (hc.differentiableAt (by norm_num)).hasFDerivAt
    have hf0 : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 := hm.mono fun _ h => h.2.1
    have hv (a : Plane) : fderiv ℝ f x (fderiv ℝ φ 0 a) = 0 :=
      DFunLike.congr_fun (hs.unique ((hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hf0)) a
    exact fun a => hQ.1 (Prod.ext ((hv a).trans (hi a).1.symm) ((hleft a).trans (hi a).2.symm))
  · intro v
    rw [← ht]
    constructor
    · exact fun hv => ⟨Q v, hQ.1 (Prod.ext ((hi (Q v)).1.trans hv.symm) (hi (Q v)).2)⟩
    · rintro ⟨a, rfl⟩
      exact (hi a).1

/-- Every embedded surface point admits a normal graph chart. -/
theorem exists_normal_chart (hs : embedded_surface S) (hx : x ∈ S) :
    ∃ n φ, normal_chart S x n φ := by
  obtain ⟨f, hf⟩ := hs x hx
  let w := (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ f x)
  have hw : w ≠ 0 := ((InnerProductSpace.toDual ℝ E3).symm.map_ne_zero_iff).mpr
    (strict_surface_equation hf).2
  have hn := norm_ne_zero_iff.mpr hw
  refine ⟨‖w‖⁻¹ • w, normal_chart_of_equation hx hf ?_ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  · intro v
    have hi : ⟪w, v⟫ = fderiv ℝ f x v := InnerProductSpace.toDual_symm_apply
    rw [real_inner_smul_left, hi, mul_eq_zero, or_iff_right (inv_ne_zero hn)]

variable {n : E3} {φ : Plane → E3}

/-- The tangent vectors generated by this chart agree with the kernel
for every regular local equation of the same surface. -/
theorem normal_chart.tangent (h : normal_chart S x n φ) (hf : defines_surface_at 2 f S x)
    (v : E3) : fderiv ℝ f x v = 0 ↔ ∃ a, fderiv ℝ φ 0 a = v := by
  obtain ⟨hn, h0, hc, hm, _, ⟨i, hi, he⟩, _⟩ := h
  have hd : HasFDerivAt f (fderiv ℝ f x) (φ 0) :=
    h0.symm ▸ (strict_surface_equation hf).1.hasFDerivAt
  have hs := hd.comp 0 (hc.differentiableAt (by norm_num)).hasFDerivAt
  have ht := hc.continuousAt.tendsto
  rw [h0] at ht
  have hz : f ∘ φ =ᶠ[𝓝 0] fun _ => 0 :=
    (hm.and (ht.eventually hf.2.2)).mono fun _ hh => hh.2.mp hh.1
  have hv (a : Plane) : fderiv ℝ f x (fderiv ℝ φ 0 a) = 0 :=
    DFunLike.congr_fun (hs.unique ((hasFDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hz)) a
  have hp (w : E3) : fderiv ℝ f x w = ⟪n, w⟫ * fderiv ℝ f x n := by
    obtain ⟨a, ha⟩ := (he (w - ⟪n, w⟫ • n)).mp (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
        mul_one, sub_self])
    have ha' := hv a
    rw [hi, ha, map_sub, map_smul, smul_eq_mul] at ha'
    exact sub_eq_zero.mp ha'
  have hfn : fderiv ℝ f x n ≠ 0 := by
    intro ht'
    exact (strict_surface_equation hf).2 (ContinuousLinearMap.ext fun w => by
      rw [hp w, ht', mul_zero, zero_apply])
  constructor
  · intro hl
    have hh := hp v
    rw [hl] at hh
    obtain ⟨a, ha⟩ := (he v).mp ((mul_eq_zero.mp hh.symm).resolve_right hfn)
    exact ⟨a, (hi a).trans ha⟩
  · rintro ⟨a, rfl⟩
    exact hv a

/-- The orthonormal frame and second fundamental form used in the
stationary contact calculation, with sign convention A = dn. -/
theorem normal_chart.frame (h : normal_chart S x n φ) :
    ∃ (b : OrthonormalBasis (Fin 2) ℝ Plane) (e : Fin 2 → E3)
      (A : Matrix (Fin 2) (Fin 2) ℝ),
      Orthonormal ℝ e ∧ (∀ j, ⟪n, e j⟫ = 0) ∧
      (∀ j, fderiv ℝ φ 0 (b j) = e j) ∧
      ∀ j k, fderiv ℝ (fderiv ℝ φ) 0 (b j) (b k) = (-A j k) • n := by
  obtain ⟨_, _, _, _, _, ⟨i, hi, he⟩, hh⟩ := h
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  choose t ht using hh
  refine ⟨b, i ∘ b, Matrix.of (fun j k => -t (b j) (b k)),
    b.orthonormal.comp_linearIsometry i, fun j => (he _).mpr ⟨b j, rfl⟩,
    fun j => hi (b j), fun j k => ?_⟩
  rw [Matrix.of_apply, neg_neg]
  exact ht _ _

end RemovableSingularityLean.FiniteGenus
