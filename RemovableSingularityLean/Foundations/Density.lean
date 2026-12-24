/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Integrand
public import RemovableSingularityLean.Foundations.Variation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Uniqueness of surface density and localized energy

§1. Regular equations defining the same surface germ have the same
tangent plane. Unit normals to that plane differ at most by sign, so the even
extension has a well-defined value without choosing an orientation. The zero-field
test gives finite area on compact subsets of the stationarity domain (§3).
-/

public section

open Bundle Set Filter MeasureTheory
open scoped Bundle ContDiff Manifold Topology InnerProductSpace

namespace RemovableSingularityLean

section LevelSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the second functional does not vanish on the kernel of the first,
the two linear coordinates fill the plane. -/
private theorem range_prod_eq_top {L M : E →L[ℝ] ℝ} (hL : L ≠ 0)
    {v : E} (hv : L v = 0) (hm : M v ≠ 0) : (L.prod M).range = ⊤ := by
  have hw : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := hw
  apply LinearMap.range_eq_top.mpr
  rintro ⟨a, b⟩
  let u := (a / L w) • w
  have hu : L u = a := by
    unfold u
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  refine ⟨u + ((b - M u) / M v) • v, ?_⟩
  change (L _, M _) = (a, b)
  rw [map_add, hu, map_smul, hv, smul_zero, add_zero, map_add, map_smul M _ v,
    smul_eq_mul, div_mul_cancel₀ _ hm, add_sub_cancel]

/-- Two local equations vanishing on the same germ cannot give independent
coordinates. The inverse function theorem would put a vertical interval through
the origin in the image of every neighborhood. -/
private theorem vanishes_on_ker [CompleteSpace E] {f g : E → ℝ} {a : E}
    {L M : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L a) (hg : HasStrictFDerivAt g M a)
    (hL : L ≠ 0) (h0 : f a = 0) (he : ∀ᶠ y in 𝓝 a, f y = 0 → g y = 0)
    {v : E} (hv : L v = 0) : M v = 0 := by
  by_contra hm
  have hmap := (hf.prodMk hg).map_nhds_eq_of_surj (range_prod_eq_top hL hv hm)
  have he' : ∀ᶠ y : ℝ × ℝ in 𝓝 (0, 0), y.1 = 0 → y.2 = 0 := by
    rw [h0, he.self_of_nhds h0] at hmap
    rw [← hmap, eventually_map]
    exact he
  have ht : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝[≠] (0 : ℝ)) (𝓝 (0, 0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, hty, ht0⟩ := ((ht.eventually he').and hn).exists
  exact ht0 (hty rfl)

end LevelSets

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
  {S W : Set N} {x : N} {f g : N → ℝ}

private theorem defines_surface_at.strict_in_chart (h : defines_surface_at 1 f S x) :
    HasStrictFDerivAt (f ∘ (extChartAt I₃ x).symm)
      ((tangentSpaceCastModel I₁ (f x)) ∘L mfderiv I₃ I₁ f x ∘L
        (tangentSpaceCastModel I₃ x).symm) (extChartAt I₃ x x) := by
  have hd := (h.1.mdifferentiableAt (by norm_num)).hasMFDerivAt.2
  have hc := (contMDiffAt_iff.mp h.1).2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hd
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hc
  exact hc.hasStrictFDerivAt hd (by norm_num)

private theorem defines_surface_at.vanishes (hf : defines_surface_at 1 f S x)
    (hg : defines_surface_at 1 g S x) (hx : x ∈ S) {v : TangentSpace I₃ x}
    (hv : mfderiv I₃ I₁ f x v = 0) : mfderiv I₃ I₁ g x v = 0 := by
  have ht := (continuousAt_extChartAt_symm (I := I₃) x).tendsto
  rw [extChartAt_to_inv] at ht
  apply vanishes_on_ker hf.strict_in_chart hg.strict_in_chart _ _ _
    (v := tangentSpaceCastModel I₃ x v) hv
  · intro h
    apply hf.2.1
    ext w
    exact DFunLike.congr_fun h (tangentSpaceCastModel I₃ x w)
  · rw [Function.comp_apply, extChartAt_to_inv]
    exact hf.2.2.self_of_nhds.mp hx
  · exact ht.eventually ((hf.2.2.and hg.2.2).mono fun _ hy => hy.2.mp ∘ hy.1.mpr)

/-- The plane at a point of the surface is independent of the regular equation. -/
theorem defines_surface_at.ker_eq (hf : defines_surface_at 1 f S x)
    (hg : defines_surface_at 1 g S x) (hx : x ∈ S) :
    (mfderiv I₃ I₁ f x).ker = (mfderiv I₃ I₁ g x).ker := by
  ext v
  exact ⟨fun h => hf.vanishes hg hx h, fun h => hg.vanishes hf hx h⟩

section Normals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalize the Riesz representative to recover the normal line of a hyperplane. -/
private theorem exists_unit_normal [CompleteSpace E] {L : E →L[ℝ] ℝ} (h : L ≠ 0) :
    ∃ ν : E, ‖ν‖ = 1 ∧ ∀ v, L v = 0 ↔ inner ℝ ν v = 0 := by
  let w := (InnerProductSpace.toDual ℝ E).symm L
  have hw : w ≠ 0 := ((InnerProductSpace.toDual ℝ E).symm.map_ne_zero_iff).mpr h
  have hn := norm_ne_zero_iff.mpr hw
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]
  · intro v
    have hi : inner ℝ w v = L v := InnerProductSpace.toDual_symm_apply
    rw [real_inner_smul_left, hi, mul_eq_zero, or_iff_right (inv_ne_zero hn)]

/-- A unit vector annihilating the orthogonal plane is one of its two unit normals. -/
private theorem normal_eq_or_eq_neg {ν η : E} (hn : ‖ν‖ = 1) (hm : ‖η‖ = 1)
    (h : ∀ v, inner ℝ ν v = 0 → inner ℝ η v = 0) : η = ν ∨ η = -ν := by
  have hη : η ∈ (ℝ ∙ ν)ᗮᗮ := by
    refine (Submodule.mem_orthogonal' _ _).mpr fun v hv => ?_
    exact h v (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
  rw [Submodule.orthogonal_orthogonal] at hη
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hη
  rw [norm_smul, Real.norm_eq_abs, hn, mul_one] at hm
  rcases (abs_eq zero_le_one).mp hm with rfl | rfl
  · exact Or.inl (one_smul _ _)
  · exact Or.inr (neg_one_smul _ _)

end Normals

variable [RiemannianBundle (fun x : N => TangentSpace I₃ x)]

/-- A pointwise unit normal exists, with the tangent plane as its orthogonal complement. -/
theorem defines_surface_at.exists_unit_normal (h : defines_surface_at 1 f S x) :
    ∃ ν : TangentSpace I₃ x, ‖ν‖ = 1 ∧
      ∀ v, mfderiv I₃ I₁ f x v = 0 ↔ inner ℝ ν v = 0 := by
  exact RemovableSingularityLean.exists_unit_normal (L := mfderiv I₃ I₁ f x) h.2.1

/-- The one-sided vanishing condition in the density definition identifies
the entire tangent plane with the orthogonal complement of the chosen unit normal. -/
theorem defines_surface_at.ker_eq_orthogonal (h : defines_surface_at 1 f S x)
    {ν : TangentSpace I₃ x} (hn : ‖ν‖ = 1)
    (ho : ∀ v, mfderiv I₃ I₁ f x v = 0 → inner ℝ ν v = 0) :
    (mfderiv I₃ I₁ f x).ker = (ℝ ∙ ν)ᗮ := by
  obtain ⟨η, hm, he⟩ := h.exists_unit_normal
  have hn' := normal_eq_or_eq_neg hm hn (fun v hv => ho v ((he v).mpr hv))
  ext v
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  change mfderiv I₃ I₁ f x v = 0 ↔ _
  rcases hn' with rfl | rfl
  · exact he v
  · rw [inner_neg_left, neg_eq_zero]
    exact he v

/-- The kernel is a two-dimensional subspace of the tangent space. -/
theorem defines_surface_at.finrank_ker (h : defines_surface_at 1 f S x) :
    Module.finrank ℝ (mfderiv I₃ I₁ f x).ker = 2 := by
  obtain ⟨ν, hn, ho⟩ := h.exists_unit_normal
  rw [h.ker_eq_orthogonal hn (fun v => (ho v).mp)]
  let : Fact (Module.finrank ℝ (TangentSpace I₃ x) = 2 + 1) :=
    ⟨by rw [(tangentSpaceCastModel I₃ x).toLinearEquiv.finrank_eq]; simp only [E3,
      finrank_euclideanSpace_fin]⟩
  exact Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))

/-- Different local equations determine the same unit normal up to sign. -/
theorem defines_surface_at.normal_eq_or_eq_neg (hf : defines_surface_at 1 f S x)
    (hg : defines_surface_at 1 g S x) (hx : x ∈ S)
    {ν η : TangentSpace I₃ x} (hn : ‖ν‖ = 1) (hm : ‖η‖ = 1)
    (ho : ∀ v, mfderiv I₃ I₁ f x v = 0 → inner ℝ ν v = 0)
    (ho' : ∀ v, mfderiv I₃ I₁ g x v = 0 → inner ℝ η v = 0) :
    η = ν ∨ η = -ν := by
  refine RemovableSingularityLean.normal_eq_or_eq_neg hn hm fun v hv => ho' v ?_
  change v ∈ (mfderiv I₃ I₁ g x).ker
  rw [← hf.ker_eq hg hx, hf.ker_eq_orthogonal hn ho]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv

variable {G : (x : N) → TangentSpace I₃ x → ℝ} {a b : ℝ}

/-- The density relation has a value at each point of an embedded surface. -/
theorem embedded_surface.exists_surface_density (hs : embedded_surface S)
    (hx : x ∈ S) (G : (x : N) → TangentSpace I₃ x → ℝ) :
    ∃ a : ℝ, surface_density G S x a := by
  obtain ⟨f, hf, hd, he⟩ := hs x hx
  have hf' : defines_surface_at 1 f S x := ⟨hf.of_le (by norm_num), hd, he⟩
  obtain ⟨ν, hn, ho⟩ := hf'.exists_unit_normal
  exact ⟨G x ν, hx, f, ν, hf', hn, fun v => (ho v).mp, rfl⟩

variable [IsManifold I₃ ∞ N]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- The even extension gives the same density for all regular equations and unit normals. -/
theorem surface_density.unique (ha : surface_density G S x a)
    (hb : surface_density G S x b) (hG : elliptic_integrand G) : a = b := by
  obtain ⟨hx, f, ν, hf, hn, ho, rfl⟩ := ha
  obtain ⟨_, g, η, hg, hm, ho', rfl⟩ := hb
  rcases hf.normal_eq_or_eq_neg hg hx hn hm ho ho' with rfl | rfl
  · rfl
  · exact (hG.map_neg x ν).symm

/-- Existence and uniqueness hold precisely on the embedded surface. -/
theorem embedded_surface.existsUnique_surface_density_iff (hs : embedded_surface S)
    (hG : elliptic_integrand G) : (∃! a : ℝ, surface_density G S x a) ↔ x ∈ S := by
  refine ⟨fun h => h.exists.elim fun _ ha => ha.1, fun hx => ?_⟩
  obtain ⟨a, ha⟩ := hs.exists_surface_density hx G
  exact ⟨a, ha, fun _ hb => hb.unique ha hG⟩

/-- The same comparability constant controls the density on every surface. -/
theorem elliptic_integrand.surface_density_bounds (hG : elliptic_integrand G) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ (S : Set N) (x : N) (a : ℝ),
      surface_density G S x a → l ≤ a ∧ a ≤ l⁻¹ := by
  obtain ⟨l, hl, hle, hb⟩ := hG.2.2
  refine ⟨l, hl, hle, ?_⟩
  rintro S x _ ⟨_, _, ν, _, hn, _, rfl⟩
  exact (hb x ν hn).1

variable [MeasurableSpace N] [BorelSpace N]

/-- For any fixed window, the localized energy is independent of the chosen density. -/
theorem has_energy.unique (ha : has_energy G S W a) (hb : has_energy G S W b)
    (hG : elliptic_integrand G) : a = b := by
  obtain ⟨hm, d, _, hd, rfl⟩ := ha
  obtain ⟨_, e, _, he, rfl⟩ := hb
  exact setIntegral_congr_fun hm fun y hy => (hd y hy).unique (he y hy) hG

/-- The positive lower bound in H1 makes the constant lower bound integrable
on every localization for which the energy is defined. -/
theorem has_energy.surfaceMeasure_lt_top (h : has_energy G S W a) (hG : elliptic_integrand G) :
    surfaceMeasure N (S ∩ W) < ⊤ := by
  obtain ⟨l, hl, _, hb⟩ := hG.surface_density_bounds
  obtain ⟨hm, d, hi, hd, _⟩ := h
  have hc : IntegrableOn (fun _ => l) (S ∩ W) (surfaceMeasure N) := by
    refine Integrable.mono' hi aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hl.le]
    exact (hb S y _ (hd y hy)).1
  exact ((integrableOn_const_iff (C := l)).mp hc).resolve_left (eNorm_ne_zero.mpr hl.ne')

variable {U K : Set N}

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
/-- Test the zero vector field and use the undeformed surface at time zero. -/
theorem variation_test.exists_has_energy {test : (ℝ → ℝ) → Prop}
    (h : variation_test G S U test) (ho : IsOpen W) (hc : IsCompact (closure W))
    (hu : closure W ⊆ U) : ∃ a : ℝ, has_energy G S W a := by
  have hz : closure {x : N | (0 : TangentSpace I₃ x) ≠ 0} ⊆ W := by
    simp only [ne_eq, not_true_eq_false, ofPred_false, closure_empty, empty_subset]
  obtain ⟨ε, Φ, e, hε, h0, _, he, _⟩ := h (fun _ => 0)
    (Bundle.contMDiff_zeroSection ℝ (fun x : N => TangentSpace I₃ x)) W ho hc hu hz
  have hinit := he 0 ⟨neg_lt_zero.mpr hε, hε⟩
  rw [h0, image_id] at hinit
  exact ⟨e 0, hinit⟩

/-- Finite area on every compact set inside the open stationarity domain.
The neighborhood used for testing comes from local compactness of the charts. -/
theorem stationary.surfaceMeasure_inter_lt_top (h : stationary G S U) (hG : elliptic_integrand G)
    (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U) :
    surfaceMeasure N (S ∩ K) < ⊤ := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  obtain ⟨V, hv, hkv, hvu, hc⟩ := exists_open_between_and_isCompact_closure hk hu hku
  obtain ⟨a, ha⟩ := variation_test.exists_has_energy h hv hc hvu
  exact lt_of_le_of_lt (measure_mono (inter_subset_inter (Subset.refl S) hkv))
    (ha.surfaceMeasure_lt_top hG)

end RemovableSingularityLean
