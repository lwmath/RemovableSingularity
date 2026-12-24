/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDegree
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local projection of the two sections in White's argument

§3. Adjoin a positive scale to the surface point. The
surface equation, the squared radius and the scaled planar projection
give four local coordinates. Restriction to unit planar vectors gives
a local inverse for the angular projection on each section.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set NormedSpace
open scoped RealInnerProductSpace

variable {B S T : Set E3} {n x : E3} {r : ℝ} {i : ℂ →ₗᵢ[ℝ] E3}
local notation "Q" => i.toContinuousLinearMap.adjoint

private theorem angular_split (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) (w : E3) :
    i (Q w) = w - ⟪w, n⟫ • n := by
  obtain ⟨a, ha⟩ := (hi (w - ⟪w, n⟫ • n)).mp (by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, sub_self])
  refine Eq.trans (congrArg i ?_) ha
  apply ext_inner_right ℝ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left, ← i.inner_map_map a b, ha,
    inner_sub_left, real_inner_smul_left, real_inner_comm (i b) n,
    (hi _).mpr ⟨b, rfl⟩, mul_zero, sub_zero]
  rfl

variable {A : E3 →L[ℝ] E3} {f : E3 → ℝ} {q : E3 →L[ℝ] ℂ}

private theorem angular_inverse (hf : defines_surface_at 2 f S x) (hx : q x ≠ 0)
    (ht : ∀ v, fderiv ℝ f x v = 0 → ⟪A x, A v⟫ = 0 →
      ∀ a : ℝ, q v = a • q x → v = 0) :
    let F := fun w : E3 × ℝ => (f w.1, ‖A w.1‖ ^ 2, w.2 • q w.1)
    let w := (x, ‖q x‖⁻¹)
    ∃ G : ℝ × ℝ × ℂ → E3 × ℝ, Tendsto G (𝓝 (F w)) (𝓝 w) ∧
      (∀ᶠ u in 𝓝 w, G (F u) = u) ∧ ∀ᶠ z in 𝓝 (F w), F (G z) = z := by
  intro F w
  have hc : ContDiffAt ℝ 2 f x := hf.1.contDiffAt
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hF : ContDiffAt ℝ 2 F w :=
    (hc.comp w contDiffAt_fst).prodMk (((A.contDiff.comp contDiff_fst).norm_sq ℝ).contDiffAt.prodMk
      (contDiffAt_snd.smul (q.contDiff.comp contDiff_fst).contDiffAt))
  let D := ContinuousLinearMap.fst ℝ E3 ℝ
  let L := ((fderiv ℝ f x).comp D).prod (((2 • innerSL ℝ (A x)).comp (A.comp D)).prod
    (‖q x‖⁻¹ • q.comp D + (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight (q x)))
  have hL : HasFDerivAt F L w :=
    ((hc.differentiableAt h2).hasFDerivAt.comp w hasFDerivAt_fst).prodMk
      ((A.hasFDerivAt.comp w hasFDerivAt_fst).norm_sq.prodMk
        (hasFDerivAt_snd.smul (q.hasFDerivAt.comp w hasFDerivAt_fst)))
  have hinj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, t⟩ hz
    have hu : fderiv ℝ f x v = 0 := congrArg Prod.fst hz
    have hv : (2 : ℕ) • ⟪A x, A v⟫ = 0 := congrArg (fun z => z.2.1) hz
    have he : ‖q x‖⁻¹ • q v + t • q x = 0 := congrArg (fun z => z.2.2) hz
    have hv' : ⟪A x, A v⟫ = 0 := by simpa [two_smul] using hv
    have hv0 : v = 0 := by
      apply ht v hu hv' (‖q x‖ * -t)
      rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left he,
        smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    subst v
    rw [map_zero, smul_zero, zero_add] at he
    exact Prod.ext rfl ((smul_eq_zero.mp he).resolve_right hx)
  have hd : Module.finrank ℝ (E3 × ℝ) = Module.finrank ℝ (ℝ × ℝ × ℂ) := by
    simp [E3, Module.finrank_prod, Complex.finrank_real_complex]
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩).toContinuousLinearEquiv
  have hh : HasStrictFDerivAt F (e : E3 × ℝ →L[ℝ] ℝ × ℝ × ℂ) w :=
    hF.hasStrictFDerivAt hL h2
  have hlim := hh.localInverse_continuousAt.tendsto
  rw [hh.localInverse_apply_image] at hlim
  exact ⟨_, hlim, hh.eventually_left_inverse, hh.eventually_right_inverse⟩

private theorem angular_section (hB : B ⊆ S ∩ T) (ho : ∀ x ∈ B, B ∈ 𝓝[S ∩ T] x)
    (hT : ∀ y, y ∈ T ↔ ‖A y‖ = r)
    {p : B → Circle} (hp : ∀ y : B, (p y).val = NormedSpace.normalize (q y.val))
    (x : B) (hf : defines_surface_at 2 f S x.val) (hx : q x.val ≠ 0)
    (ht : ∀ v, fderiv ℝ f x.val v = 0 → ⟪A x.val, A v⟫ = 0 →
      ∀ a : ℝ, q v = a • q x.val → v = 0) :
    ∃ φ : Circle → E3, Tendsto φ (𝓝 (p x)) (𝓝 x.val) ∧
      (∀ᶠ y in 𝓝 x, φ (p y) = y.val) ∧
      ∀ᶠ z in 𝓝 (p x), ∃ h : φ z ∈ B, p ⟨φ z, h⟩ = z := by
  let F := fun w : E3 × ℝ => (f w.1, ‖A w.1‖ ^ 2, w.2 • q w.1)
  let w := fun y : B => (y.val, ‖q y.val‖⁻¹)
  let j := fun z : Circle => ((0 : ℝ), r ^ 2, z.val)
  obtain ⟨G, hG, hl, hr⟩ := angular_inverse hf hx ht
  have he (y : B) (hy : y.val ∈ S ↔ f y.val = 0) : F (w y) = j (p y) := by
    obtain ⟨hyS, hyT⟩ := hB y.property
    unfold F w j
    rw [hy.mp hyS, (hT y.val).mp hyT, hp]
    rfl
  have hj : Tendsto j (𝓝 (p x)) (𝓝 (F (w x))) := by
    rw [he x hf.2.2.self_of_nhds]
    exact (show Continuous j by unfold j; fun_prop).tendsto _
  have hlim : Tendsto (G ∘ j) (𝓝 (p x)) (𝓝 (w x)) := hG.comp hj
  let φ := fun z : Circle => (G (j z)).1
  have hφ : Tendsto φ (𝓝 (p x)) (𝓝 x.val) := hlim.fst_nhds
  refine ⟨φ, hφ, ?_, ?_⟩
  · have hw : ContinuousAt w x := continuousAt_subtype_val.prodMk
      (q.continuous.continuousAt.comp continuousAt_subtype_val |>.norm.inv₀
        (norm_ne_zero_iff.mpr hx))
    filter_upwards [hw.eventually hl, (continuous_subtype_val.tendsto x).eventually hf.2.2]
      with y hy hy'
    change G (F (w y)) = w y at hy
    rw [he y hy'] at hy
    exact congrArg Prod.fst hy
  · obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (ho _ x.property)
    have hpos : 0 < (w x).2 := inv_pos.mpr (norm_pos_iff.mpr hx)
    filter_upwards [hφ.eventually hf.2.2, hφ.eventually hV,
      hlim.snd_nhds.eventually (lt_mem_nhds hpos), hj.eventually hr] with z hz hzV hs hz'
    change F (G (j z)) = j z at hz'
    have hzero : f (φ z) = 0 := congrArg Prod.fst hz'
    have heq : ‖A (φ z)‖ ^ 2 = r ^ 2 := congrArg (fun u => u.2.1) hz'
    have hq : (G (j z)).2 • q (φ z) = z.val := congrArg (fun u => u.2.2) hz'
    have hr0 : 0 ≤ r := ((hT x.val).mp (hB x.property).2) ▸ norm_nonneg _
    have ht' : φ z ∈ T := (hT _).mpr ((sq_eq_sq₀ (norm_nonneg _) hr0).mp heq)
    have hb : φ z ∈ B := hsub ⟨hzV, hz.mpr hzero, ht'⟩
    refine ⟨hb, Subtype.ext ?_⟩
    rw [hp]
    change NormedSpace.normalize (q (φ z)) = z.val
    rw [← normalize_smul_of_pos (show 0 < (G (j z)).2 from hs), hq]
    simp only [NormedSpace.normalize, Circle.norm_coe, inv_one, one_smul]

private theorem angular_local_homeomorph (hs : embedded_surface S)
    (hB : B ⊆ S ∩ T) (ho : ∀ x ∈ B, B ∈ 𝓝[S ∩ T] x)
    (hT : ∀ y, y ∈ T ↔ ‖A y‖ = r)
    {p : B → Circle} (hp : ∀ y : B, (p y).val = NormedSpace.normalize (q y.val))
    (ht : ∀ x ∈ B, ∀ f, defines_surface_at 2 f S x →
      ∀ v, fderiv ℝ f x v = 0 → ⟪A x, A v⟫ = 0 →
      ∀ a : ℝ, q v = a • q x → v = 0) : IsLocalHomeomorph p := by
  have hn (x : B) : q x.val ≠ 0 := by
    intro he
    apply (p x).coe_ne_zero
    rw [hp, he, NormedSpace.normalize_zero_eq_zero]
  have hc : Continuous p := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun x : B => (p x).val)
    simp_rw [hp, NormedSpace.normalize]
    have hq : Continuous (fun x : B => q x.val) := q.continuous.comp continuous_subtype_val
    exact (hq.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hq
  have hopen : IsOpenMap p := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨f, hf⟩ := hs _ (hB x.property).1
    obtain ⟨φ, hφ, _, hr⟩ := angular_section hB ho hT hp x hf (hn x) (ht _ x.property _ hf)
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    filter_upwards [hr, hφ.eventually (hV.mem_nhds (show x.val ∈ V from hx))] with z hz hzV
    obtain ⟨hb, he⟩ := hz
    exact ⟨⟨φ z, hb⟩, hzV, he⟩
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨f, hf⟩ := hs _ (hB x.property).1
  obtain ⟨φ, _, hl, _⟩ := angular_section hB ho hT hp x hf (hn x) (ht _ x.property _ hf)
  obtain ⟨V, hV, hv, hx⟩ := _root_.mem_nhds_iff.mp hl
  refine ⟨V, hv.mem_nhds hx, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ (hopen.comp hv.isOpenMap_subtype_val)⟩
  intro y z h
  exact Subtype.ext (Subtype.ext ((show φ (p y.val) = y.val.val from hV y.property).symm.trans
    ((congrArg φ h).trans (hV z.property))))

private theorem angular_zero (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) {v : E3}
    (ht : |⟪v, n⟫| ≤ ‖v‖ / 2) (hv : Q v = 0) : v = 0 := by
  have he := angular_split hn hi v
  rw [hv, map_zero, eq_comm, sub_eq_zero] at he
  have h := congrArg norm he
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs] at h
  exact norm_le_zero_iff.mp (by linarith only [h, ht])

private theorem angular_spherical_tangent (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w) {v : E3}
    (hh : |⟪x, n⟫| < ‖x‖ / 2) (ht : |⟪v, n⟫| ≤ ‖v‖ / 2)
    (hv : ⟪x, v⟫ = 0) (a : ℝ) (ha : Q v = a • Q x) : v = 0 := by
  apply angular_zero hn hi ht
  by_contra hq
  have hpos := norm_pos_iff.mpr hq
  have hle (w : E3) : ‖w‖ ≤ ‖Q w‖ + |⟪w, n⟫| := by
    have h := norm_add_le (i (Q w)) (⟪w, n⟫ • n)
    rwa [i.norm_map, angular_split hn hi, sub_add_cancel, norm_smul, hn, mul_one,
      Real.norm_eq_abs] at h
  have hx : |⟪x, n⟫| < ‖Q x‖ := by linarith only [hle x, hh]
  have hv' : |⟪v, n⟫| ≤ ‖Q v‖ := by linarith only [hle v, ht]
  have hs : |⟪x, n⟫| * |⟪v, n⟫| < ‖Q x‖ * ‖Q v‖ :=
    (mul_le_mul_of_nonneg_left hv' (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hx hpos)
  have he : ⟪Q x, Q v⟫ = -(⟪x, n⟫ * ⟪v, n⟫) := by
    rw [← i.inner_map_map, angular_split hn hi x, inner_sub_left,
      real_inner_smul_left, real_inner_comm (i (Q v)) n, (hi _).mpr ⟨Q v, rfl⟩,
      mul_zero, sub_zero, angular_split hn hi v, inner_sub_right, hv, real_inner_smul_right,
      zero_sub, mul_comm]
  apply hs.ne
  rw [← abs_mul, ← abs_neg, ← he, ha, real_inner_smul_right, real_inner_self_eq_norm_sq,
    abs_mul, abs_of_nonneg (sq_nonneg ‖Q x‖), norm_smul, Real.norm_eq_abs]
  ring

private theorem angular_coordinates (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w)
    {p : B → Circle} (hp : ∀ y : B, i (p y).val = normalize (y.val - ⟪y.val, n⟫ • n))
    (y : B) : (p y).val = NormedSpace.normalize (Q y.val) := by
  apply i.injective
  rw [hp, ← angular_split hn hi, NormedSpace.normalize, NormedSpace.normalize, i.norm_map,
    map_smul]

/-- For a relatively open spherical section, a small height and a
small vertical component of each section tangent suffice for the
great-circle projection to be a local homeomorphism. -/
theorem white_spherical_local_homeomorph (hs : embedded_surface S)
    (hB : B ⊆ S ∩ sphere (0 : E3) r) (ho : ∀ x ∈ B, B ∈ 𝓝[S ∩ sphere (0 : E3) r] x)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w)
    (hh : ∀ x ∈ B, |⟪x, n⟫| < ‖x‖ / 2)
    (ht : ∀ x ∈ B, ∀ f, defines_surface_at 2 f S x →
      ∀ v, fderiv ℝ f x v = 0 → ⟪x, v⟫ = 0 → |⟪v, n⟫| ≤ ‖v‖ / 2)
    (p : B → Circle) (hp : ∀ y : B, i (p y).val = normalize (y.val - ⟪y.val, n⟫ • n)) :
    IsLocalHomeomorph p := by
  refine angular_local_homeomorph (A := ContinuousLinearMap.id ℝ E3) (r := r)
    hs hB ho (fun _ => mem_sphere_zero_iff_norm) (angular_coordinates hn hi hp) ?_
  intro x hx f hf v hd hv a ha
  exact angular_spherical_tangent hn hi (hh _ hx) (ht x hx f hf v hd hv) hv a ha

/-- On a relatively open cylindrical section, a small vertical
component of the section tangents suffices. No height estimate
or regularity of a prior section parametrization is required. -/
theorem white_cylindrical_local_homeomorph (hs : embedded_surface S)
    (hB : B ⊆ S ∩ {y | ‖y - ⟪y, n⟫ • n‖ = r})
    (ho : ∀ x ∈ B, B ∈ 𝓝[S ∩ {y | ‖y - ⟪y, n⟫ • n‖ = r}] x)
    (hn : ‖n‖ = 1) (hi : ∀ w, ⟪w, n⟫ = 0 ↔ ∃ z, i z = w)
    (ht : ∀ x ∈ B, ∀ f, defines_surface_at 2 f S x →
      ∀ v, fderiv ℝ f x v = 0 → ⟪x - ⟪x, n⟫ • n, v - ⟪v, n⟫ • n⟫ = 0 →
        |⟪v, n⟫| ≤ ‖v‖ / 2)
    (p : B → Circle) (hp : ∀ y : B, i (p y).val = normalize (y.val - ⟪y.val, n⟫ • n)) :
    IsLocalHomeomorph p := by
  let P := i.toContinuousLinearMap.comp Q
  have he (y) : P y = y - ⟪y, n⟫ • n := angular_split hn hi y
  refine angular_local_homeomorph (A := P) (r := r) hs hB ho
    (fun y => by rw [he]; rfl) (angular_coordinates hn hi hp) ?_
  intro x hx f hf v hd hv a ha
  have hv' := hv
  rw [he, he] at hv'
  apply angular_zero hn hi (ht x hx f hf v hd hv')
  change ⟪i (Q x), i (Q v)⟫ = 0 at hv
  rw [i.inner_map_map, ha, real_inner_smul_right, real_inner_self_eq_norm_sq] at hv
  rw [ha]
  rcases mul_eq_zero.mp hv with h | h
  · rw [h, zero_smul]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h), smul_zero]

end RemovableSingularityLean.RemovalCriteria
