/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Levels
import RemovableSingularityLean.FiniteGenus.Tangencies
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Inverting the direction of a comparison disk

§3. We use the sphere parametrization
`v ↦ normalize v` near each unit direction. Its derivative removes the
radial component, so the C¹ error below only uses values on the sphere.
The degree-one extension preserves radii. Its difference from the identity
is globally Lipschitz, even though it need not be differentiable at zero.
-/

public section

open Set Filter Topology NormedSpace
open scoped RealInnerProductSpace NNReal

namespace RemovableSingularityLean.FiniteGenus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The parameter error of a sphere map in the coordinates used by
`normalized_direction_close`, with the reference map `normalize`. -/
@[expose] noncomputable def directionError (f : V → V) (e : V) : ℝ :=
  ‖f e - e‖ + ‖fderiv ℝ (f ∘ normalize) e - fderiv ℝ (normalize : V → V) e‖

/-- The positively homogeneous extension of the restriction of f to the unit sphere. -/
@[expose] noncomputable def radialDirection (f : V → V) (v : V) : V :=
  ‖v‖ • f (normalize v)

variable {f : V → V} {v e : V} {c : ℝ}

theorem radialDirection_unit (f : V → V) (he : ‖e‖ = 1) : radialDirection f e = f e := by
  rw [radialDirection, normalize_eq_self_of_norm_eq_one he, he, one_smul]

theorem norm_radialDirection (hu : ∀ e, ‖e‖ = 1 → ‖f e‖ = 1) (v : V) :
    ‖radialDirection f v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp only [hv, radialDirection, norm_zero, zero_smul]
  rw [radialDirection, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
    hu _ (norm_normalize hv), mul_one]

private theorem normalize_regular_at (hv : v ≠ 0) : ContDiffAt ℝ 1 (normalize : V → V) v :=
  ((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id

/-- Use the estimate of §3 in the normalization coordinates.
The admissible size of the spatial graph gradient g and its parameter
derivative is independent of the direction and the spatial point. -/
theorem directionError_of_normalized_graph (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f g : V → V) (e : V), ‖e‖ = 1 → DifferentiableAt ℝ g e →
      (∀ᶠ b in 𝓝 e, f (normalize b) = normalize (normalize b - g b)) →
      ‖g e‖ < δ → ‖fderiv ℝ g e‖ < δ → directionError f e < ε := by
  have hD : ContinuousOn (fderiv ℝ (normalize : V → V)) (Metric.sphere 0 1) := by
    intro e he
    rw [Metric.mem_sphere, dist_zero_right] at he
    have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
    exact ((normalize_regular_at hn).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hD
  obtain ⟨δ, hδ, h⟩ := normalized_direction_close V V M hε
  refine ⟨δ, hδ, fun f g e he hg hf h₀ h₁ => ?_⟩
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hu := (eventually_ne_nhds hn).mono fun _ hb => norm_normalize hb
  have hd := (normalize_regular_at hn).differentiableAt one_ne_zero
  have hb := h normalize g (f ∘ normalize) e hd hg hu hf
    (hM e (by rw [Metric.mem_sphere, dist_zero_right, he])) h₀ h₁
  rw [Function.comp_apply, normalize_eq_self_of_norm_eq_one he] at hb
  exact hb

private theorem radialDirection_smul (f : V → V) {t : ℝ} (ht : 0 < t) (v : V) :
    radialDirection f (t • v) = t • radialDirection f v := by
  rw [radialDirection, normalize_smul_of_pos ht, norm_smul, Real.norm_of_nonneg ht.le,
    mul_smul, radialDirection]

private theorem radialDirection_differentiable (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ f e)
    (hv : v ≠ 0) : DifferentiableAt ℝ (radialDirection f) v :=
  ((contDiffAt_norm ℝ (n := 1) hv).differentiableAt one_ne_zero).smul
    ((hf _ (norm_normalize hv)).comp v ((normalize_regular_at hv).differentiableAt one_ne_zero))

private theorem radialDirection_fderiv_normalize
    (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ f e) (hv : v ≠ 0) :
    fderiv ℝ (radialDirection f) v = fderiv ℝ (radialDirection f) (normalize v) := by
  have hn := norm_ne_zero_iff.mp ((norm_normalize hv).trans_ne one_ne_zero)
  have ht := norm_pos_iff.mpr hv
  have hd := (radialDirection_differentiable hf hv).hasFDerivAt
  have he := (radialDirection_differentiable hf hn).hasFDerivAt
  have h : HasFDerivAt (fun y => radialDirection f (‖v‖ • y))
      ((fderiv ℝ (radialDirection f) v).comp (‖v‖ • ContinuousLinearMap.id ℝ V))
      (normalize v) := by
    have hg : HasFDerivAt (radialDirection f) (fderiv ℝ (radialDirection f) v)
        (‖v‖ • normalize v) := by rw [norm_smul_normalize]; exact hd
    exact hg.comp _ ((hasFDerivAt_id _).fun_const_smul ‖v‖)
  simp_rw [radialDirection_smul f ht] at h
  have heq := h.unique (he.fun_const_smul ‖v‖)
  ext w
  have hw := DFunLike.congr_fun heq w
  change fderiv ℝ (radialDirection f) v (‖v‖ • w) =
    ‖v‖ • fderiv ℝ (radialDirection f) (normalize v) w at hw
  rw [map_smul] at hw
  exact smul_right_injective V ht.ne' hw

variable [Nontrivial V]

private theorem radialDirection_bound_unit (he : ‖e‖ = 1) (hf : DifferentiableAt ℝ f e) :
    ‖fderiv ℝ (radialDirection f) e - ContinuousLinearMap.id ℝ V‖ ≤ directionError f e := by
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hr := (contDiffAt_norm ℝ (n := 1) hn).differentiableAt one_ne_zero
  have ha := (normalize_regular_at hn).differentiableAt one_ne_zero
  have hf' : DifferentiableAt ℝ f (normalize e) := by
    rwa [normalize_eq_self_of_norm_eq_one he]
  have hg := hf'.comp e ha
  have hd := hr.hasFDerivAt.fun_smul (hg.hasFDerivAt.fun_sub ha.hasFDerivAt)
  have hi := hr.hasFDerivAt.fun_smul hg.hasFDerivAt
  have heq : (fun y => ‖y‖ • ((f ∘ normalize) y - normalize y)) =
      (fun y => radialDirection f y - y) := by
    funext y
    rw [smul_sub, norm_smul_normalize]
    rfl
  rw [heq] at hd
  have h := (hi.differentiableAt.hasFDerivAt.fun_sub (hasFDerivAt_id e)).unique hd
  change fderiv ℝ (radialDirection f) e - ContinuousLinearMap.id ℝ V = _ at h
  rw [h, he, one_smul]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_fderiv_norm hr, one_mul,
    Function.comp_apply, normalize_eq_self_of_norm_eq_one he, add_comm]
  exact le_rfl

/-- The C¹ error on the sphere controls the full differential on every ray. -/
theorem radialDirection_bound (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ f e)
    (hb : ∀ e, ‖e‖ = 1 → directionError f e ≤ c) (hv : v ≠ 0) :
    ‖fderiv ℝ (radialDirection f) v - ContinuousLinearMap.id ℝ V‖ ≤ c := by
  rw [radialDirection_fderiv_normalize hf hv]
  have hn := norm_normalize hv
  exact (radialDirection_bound_unit hn (hf _ hn)).trans (hb _ hn)

omit [Nontrivial V] in
private theorem radialDirection_sub_bound (hb : ∀ e, ‖e‖ = 1 → directionError f e ≤ c) (v : V) :
    ‖radialDirection f v - v‖ ≤ c * ‖v‖ := by
  by_cases hv : v = 0
  · simp only [hv, radialDirection, norm_zero, zero_smul, sub_self, mul_zero, le_refl]
  have h : ‖f (normalize v) - normalize v‖ ≤ c :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hb _ (norm_normalize hv))
  have heq : radialDirection f v - v = ‖v‖ • (f (normalize v) - normalize v) := by
    rw [smul_sub, norm_smul_normalize, radialDirection]
  rw [heq, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The only segments on which the derivative bound cannot be applied
directly pass through zero. On these, the distances to zero add exactly. -/
theorem radialDirection_chord (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ f e)
    (hb : ∀ e, ‖e‖ = 1 → directionError f e ≤ c) (u v : V) :
    ‖radialDirection f u - radialDirection f v - (u - v)‖ ≤ c * ‖u - v‖ := by
  by_cases hz : 0 ∈ segment ℝ u v
  · have hadd := dist_add_dist_of_mem_segment hz
    rw [dist_zero_right, dist_zero_left, dist_eq_norm] at hadd
    rw [sub_sub_sub_comm, ← hadd, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (radialDirection_sub_bound hb u)
      (radialDirection_sub_bound hb v))
  have hne (w : V) (hw : w ∈ segment ℝ u v) : w ≠ 0 := fun h => hz (h ▸ hw)
  exact (convex_segment u v).norm_image_sub_le_of_norm_fderiv_le'
    (φ := ContinuousLinearMap.id ℝ V)
    (fun w hw => radialDirection_differentiable hf (hne w hw))
    (fun w hw => radialDirection_bound hf hb (hne w hw))
    (right_mem_segment ℝ u v) (left_mem_segment ℝ u v)

section Global

variable [CompleteSpace V]

/-- Global invertibility follows from a contraction estimate on the
difference from the identity. No differentiability at zero is used. -/
theorem radialDirection_bijective (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ f e)
    (hc : c < 1) (hb : ∀ e, ‖e‖ = 1 → directionError f e ≤ c) :
    Function.Bijective (radialDirection f) := by
  let L := ContinuousLinearEquiv.refl ℝ V
  have ha : ApproximatesLinearOn (radialDirection f) (L : V →L[ℝ] V) univ c.toNNReal := by
    intro u _ v _
    exact (radialDirection_chord hf hb u v).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  have h : Subsingleton V ∨ c.toNNReal < ‖(L.symm : V →L[ℝ] V)‖₊⁻¹ := by
    right
    change c.toNNReal < ‖ContinuousLinearMap.id ℝ V‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id, inv_one]
    exact Real.toNNReal_lt_one.mpr hc
  exact ⟨injOn_univ.mp (ha.injOn h), ha.surjective h⟩

/-- §3. For a fixed spatial point the unit direction map is a
bijection of the sphere. The same extension gives the joint inverse below. -/
theorem direction_bijOn (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ f e)
    (hu : ∀ e, ‖e‖ = 1 → ‖f e‖ = 1)
    (hc : c < 1) (hb : ∀ e, ‖e‖ = 1 → directionError f e ≤ c) :
    BijOn f {e | ‖e‖ = 1} {e | ‖e‖ = 1} := by
  obtain ⟨hi, hs⟩ := radialDirection_bijective hf hc hb
  refine ⟨fun e he => hu e he, ?_, ?_⟩
  · intro a ha b hb' he
    apply hi
    rw [radialDirection_unit f ha, radialDirection_unit f hb', he]
  · intro n hn
    obtain ⟨e, he⟩ := hs n
    have hu' : ‖e‖ = 1 := (norm_radialDirection hu e).symm.trans (he ▸ hn)
    exact ⟨e, hu', (radialDirection_unit f hu').symm.trans he⟩

end Global

section Tangent

omit [Nontrivial V] in
private theorem norm_normalize_tangent (he : ‖e‖ = 1) (hv : ⟪e, v⟫ = 0) :
    fderiv ℝ (norm : V → ℝ) e v = 0 ∧ fderiv ℝ (normalize : V → V) e v = v := by
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hr := (contDiffAt_norm ℝ (n := 1) hn).differentiableAt one_ne_zero
  have ha := (normalize_regular_at hn).differentiableAt one_ne_zero
  have ho := derivative_unit_orthogonal ha
    ((eventually_ne_nhds hn).mono fun _ h => norm_normalize h) v
  have hd := hr.hasFDerivAt.fun_smul ha.hasFDerivAt
  simp_rw [norm_smul_normalize] at hd
  have hw := DFunLike.congr_fun (hd.unique (hasFDerivAt_id e)) v
  rw [he, one_smul, normalize_eq_self_of_norm_eq_one he] at hw
  change fderiv ℝ (normalize : V → V) e v + fderiv ℝ (norm : V → ℝ) e v • e = v at hw
  have hh := congrArg (fun w => ⟪e, w⟫) hw
  rw [normalize_eq_self_of_norm_eq_one he] at ho
  simp only [inner_add_right, ho, zero_add, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one, hv] at hh
  rw [hh, zero_smul, add_zero] at hw
  exact ⟨hh, hw⟩

omit [Nontrivial V] in
/-- On tangent vectors, radial extension does not alter the derivative. -/
theorem radialDirection_tangent (hf : DifferentiableAt ℝ f e) (he : ‖e‖ = 1)
    (hv : ⟪e, v⟫ = 0) :
    fderiv ℝ (radialDirection f) e v = fderiv ℝ f e v := by
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hr := (contDiffAt_norm ℝ (n := 1) hn).differentiableAt one_ne_zero
  have ha := (normalize_regular_at hn).differentiableAt one_ne_zero
  have hf' : HasFDerivAt f (fderiv ℝ f e) (normalize e) := by
    rw [normalize_eq_self_of_norm_eq_one he]
    exact hf.hasFDerivAt
  have hd := hr.hasFDerivAt.fun_smul (hf'.comp e ha.hasFDerivAt)
  obtain ⟨hz, hw⟩ := norm_normalize_tangent he hv
  unfold radialDirection
  erw [hd.fderiv]
  rw [he, one_smul]
  change fderiv ℝ f e (fderiv ℝ (normalize : V → V) e v) +
    fderiv ℝ (norm : V → ℝ) e v • _ = _
  rw [hw, hz, zero_smul, add_zero]

private theorem radialDirection_derivative_injective (hf : DifferentiableAt ℝ f e)
    (he : ‖e‖ = 1) (hb : directionError f e < 1) :
    Function.Injective (fderiv ℝ (radialDirection f) e) :=
  angular_derivative_injective (L := ContinuousLinearMap.id ℝ V)
    (fun v => (one_mul ‖v‖).le) ((radialDirection_bound_unit he hf).trans_lt hb)

/-- §3. The derivative restricts to a bijection of
the two tangent hyperplanes, irrespective of how f is extended. -/
theorem direction_derivative_bijOn [FiniteDimensional ℝ V]
    (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ f e)
    (hu : ∀ e, ‖e‖ = 1 → ‖f e‖ = 1) (he : ‖e‖ = 1) (hb : directionError f e < 1) :
    BijOn (fderiv ℝ f e) {v | ⟪e, v⟫ = 0} {w | ⟪f e, w⟫ = 0} := by
  let L := fderiv ℝ (radialDirection f) e
  have hi : Function.Injective L := radialDirection_derivative_injective (hf e he) he hb
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hi
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hd := (radialDirection_differentiable hf hn).hasFDerivAt.norm_sq
  simp_rw [norm_radialDirection hu] at hd
  have h (v : V) : ⟪f e, L v⟫ = ⟪e, v⟫ := by
    have hh := DFunLike.congr_fun (hd.unique (hasFDerivAt_id e).norm_sq) v
    rw [radialDirection_unit f he] at hh
    change 2 • ⟪f e, L v⟫ = 2 • ⟪e, v⟫ at hh
    rw [two_smul, two_smul] at hh
    linarith only [hh]
  have ht (v : V) (hv : ⟪e, v⟫ = 0) : L v = fderiv ℝ f e v :=
    radialDirection_tangent (hf e he) he hv
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · change ⟪f e, fderiv ℝ f e v⟫ = 0
    rw [← ht v hv, h]
    exact hv
  · intro a ha b hb' heq
    exact hi ((ht a ha).trans (heq.trans (ht b hb').symm))
  · intro w hw
    obtain ⟨v, rfl⟩ := hs w
    have hv := (h v).symm.trans hw
    exact ⟨v, hv, (ht v hv).symm⟩

end Tangent

section Joint

variable {X : Type*} {N : X × V → V} {x : X} {n : V}

/-- E from §3, extended by inverting the degree-one map on each fiber.
Both signs of a unit surface normal are handled by this one function. -/
@[expose] noncomputable def directionInverse (N : X × V → V) (q : X × V) : V :=
  Function.invFun (radialDirection (N ∘ Prod.mk q.1)) q.2

/-- At every unit normal the inverse picks the unique unit direction
whose comparison disk has that normal. -/
theorem directionInverse_spec [CompleteSpace V]
    (hf : ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ (N ∘ Prod.mk x) e)
    (hu : ∀ e, ‖e‖ = 1 → ‖N (x, e)‖ = 1)
    (hc : c < 1) (hb : ∀ e, ‖e‖ = 1 → directionError (N ∘ Prod.mk x) e ≤ c)
    (hn : ‖n‖ = 1) :
    ‖directionInverse N (x, n)‖ = 1 ∧ N (x, directionInverse N (x, n)) = n ∧
      ∀ e, ‖e‖ = 1 → (directionInverse N (x, n) = e ↔ N (x, e) = n) := by
  let f := N ∘ Prod.mk x
  let a := directionInverse N (x, n)
  obtain ⟨hi, hs⟩ := radialDirection_bijective hf hc hb
  have ha : radialDirection f a = n := Function.rightInverse_invFun hs n
  have h1 : ‖a‖ = 1 := by rw [← norm_radialDirection (f := f) hu a, ha, hn]
  have h2 : N (x, a) = n := (radialDirection_unit f h1).symm.trans ha
  refine ⟨h1, h2, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (congrArg f h.symm).trans h2
  · exact hi (ha.trans (h.symm.trans (radialDirection_unit f he).symm))

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [Nontrivial V] in
private theorem direction_slice (hN : ContDiffAt ℝ 1 N (x, e)) :
    DifferentiableAt ℝ (N ∘ Prod.mk x) e :=
  ((hN.differentiableAt one_ne_zero).hasFDerivAt.comp e
    ((hasFDerivAt_const x e).prodMk (hasFDerivAt_id e))).differentiableAt

private theorem inverse_at_image (hN : ContDiffAt ℝ 1 N (x, e)) (he : ‖e‖ = 1)
    (hc : c < 1)
    (hf : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → DifferentiableAt ℝ (N ∘ Prod.mk y) e ∧
      directionError (N ∘ Prod.mk y) e ≤ c) :
    ContDiffAt ℝ 1 (directionInverse N) (x, N (x, e)) := by
  let G : X × V → V := fun q => radialDirection (N ∘ Prod.mk q.1) q.2
  let H : X × V → X × V := fun q => (q.1, G q)
  let K : X × V → X × V := fun q => (q.1, directionInverse N q)
  have hn := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hN' : ContDiffAt ℝ 1 N (x, normalize e) := by
    rwa [normalize_eq_self_of_norm_eq_one he]
  have hG : ContDiffAt ℝ 1 G (x, e) :=
    ((contDiffAt_norm ℝ hn).comp (x, e) (f := Prod.snd) contDiffAt_snd).smul
      (hN'.comp (x, e) (f := fun q : X × V => (q.1, normalize q.2))
        (contDiffAt_fst.prodMk ((normalize_regular_at hn).comp (x, e) (f := Prod.snd)
          contDiffAt_snd)))
  have hH : ContDiffAt ℝ 1 H (x, e) := contDiffAt_fst.prodMk hG
  have hd := (hG.differentiableAt one_ne_zero).hasFDerivAt
  have hi : Function.Injective (fderiv ℝ H (x, e)) := by
    have hj := hd.comp e ((hasFDerivAt_const (𝕜 := ℝ) x e).prodMk (hasFDerivAt_id _))
    have ht := radialDirection_derivative_injective (direction_slice hN) he
      ((hf.self_of_nhds e he).2.trans_lt hc)
    change Function.Injective (fderiv ℝ (G ∘ Prod.mk x) e) at ht
    rw [hj.fderiv] at ht
    suffices hk : ∀ v, fderiv ℝ H (x, e) v = 0 → v = 0 by
      exact fun a b h => sub_eq_zero.mp (hk (a - b) (by rw [map_sub, h, sub_self]))
    rintro ⟨a, b⟩ h
    unfold H at h
    erw [(hasFDerivAt_fst.prodMk hd).fderiv] at h
    have ha : a = 0 := congrArg Prod.fst h
    subst a
    have hzero : fderiv ℝ G (x, e) (0, b) = 0 := congrArg Prod.snd h
    have hb' : b = 0 := ht (hzero.trans (map_zero _).symm)
    exact Prod.ext rfl hb'
  let J := (fderiv ℝ H (x, e)).toLinearMap
  have hj : Function.Bijective J :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  let B := (LinearEquiv.ofBijective J hj).toContinuousLinearEquiv
  have hB : HasFDerivAt H (B : X × V →L[ℝ] X × V) (x, e) :=
    (hH.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hH.hasStrictFDerivAt hB one_ne_zero
  have hleft : ∀ᶠ q in 𝓝 (x, e), K (H q) = q := by
    filter_upwards [(continuous_fst.tendsto (x, e)).eventually hf] with q hq
    have hiq := (radialDirection_bijective (fun a ha => (hq a ha).1) hc
      (fun a ha => (hq a ha).2)).1
    exact Prod.ext rfl (Function.leftInverse_invFun hiq q.2)
  have hK : ContDiffAt ℝ 1 K (H (x, e)) :=
    (hH.to_localInverse hB one_ne_zero).congr_of_eventuallyEq (hs.localInverse_unique hleft)
  have heq : H (x, e) = (x, N (x, e)) := Prod.ext rfl (radialDirection_unit _ he)
  rw [heq] at hK
  exact hK.snd


/-- The inverse is jointly C¹ near each spatial point and each unit normal.
The smallness bound is uniform only in a neighborhood of the spatial point. -/
theorem contDiffAt_directionInverse (hc : c < 1)
    (h : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 N (y, e) ∧
      ‖N (y, e)‖ = 1 ∧ directionError (N ∘ Prod.mk y) e ≤ c) (hn : ‖n‖ = 1) :
    ContDiffAt ℝ 1 (directionInverse N) (x, n) := by
  have hx := h.self_of_nhds
  obtain ⟨he, heq, _⟩ := directionInverse_spec (N := N)
    (fun e he => direction_slice (hx e he).1) (fun e he => (hx e he).2.1)
    hc (fun e he => (hx e he).2.2) hn
  have hi := inverse_at_image (hx _ he).1 he hc (h.mono fun y hy e he =>
    ⟨direction_slice (hy e he).1, (hy e he).2.2⟩)
  rwa [heq] at hi

/-- Differentiate E on the sphere, including variation of the spatial
point. The resulting direction is tangent at e and solves the linearized
normal equation. Taking u = 0 gives the inverse angular differential. -/
theorem directionInverse_derivative (hc : c < 1)
    (h : ∀ᶠ y in 𝓝 x, ∀ e, ‖e‖ = 1 → ContDiffAt ℝ 1 N (y, e) ∧
      ‖N (y, e)‖ = 1 ∧ directionError (N ∘ Prod.mk y) e ≤ c)
    (hn : ‖n‖ = 1) (u : X) (hv : ⟪n, v⟫ = 0) :
    let e := directionInverse N (x, n)
    let w := fderiv ℝ (directionInverse N) (x, n) (u, v)
    ⟪e, w⟫ = 0 ∧ fderiv ℝ N (x, e) (u, w) = v := by
  let p := (x, n)
  let a := fun q : X × V => (q.1, normalize q.2)
  let F := directionInverse N ∘ a
  have hn' := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have heq : a p = p := Prod.ext rfl (normalize_eq_self_of_norm_eq_one hn)
  have ht := ((normalize_regular_at hn').differentiableAt one_ne_zero).hasFDerivAt
  have ht' := ht.comp p (f := Prod.snd) hasFDerivAt_snd
  have ha := hasFDerivAt_fst.prodMk ht'
  have hi := ((contDiffAt_directionInverse hc h hn).differentiableAt one_ne_zero).hasFDerivAt
  have hi' : HasFDerivAt (directionInverse N) (fderiv ℝ (directionInverse N) p) (a p) :=
    heq.symm ▸ hi
  have hF := hi'.comp p (f := a) ha
  have hs : ∀ᶠ q in 𝓝 p, ‖F q‖ = 1 ∧ N (q.1, F q) = normalize q.2 := by
    filter_upwards [(continuous_fst.tendsto p).eventually h,
      (continuous_snd.tendsto p).eventually (eventually_ne_nhds hn')] with q hq hne
    obtain ⟨hu, hr, _⟩ := directionInverse_spec (N := N) (x := q.1)
      (fun e he => direction_slice (hq e he).1) (fun e he => (hq e he).2.1)
      hc (fun e he => (hq e he).2.2) (norm_normalize hne)
    exact ⟨hu, hr⟩
  have ho := derivative_unit_orthogonal hF.differentiableAt (hs.mono fun _ hq => hq.1) (u, v)
  have hN := ((h.self_of_nhds _ hs.self_of_nhds.1).1.differentiableAt one_ne_zero).hasFDerivAt
  have hg := hN.comp p (f := fun q : X × V => (q.1, F q)) (hasFDerivAt_fst.prodMk hF)
  have hh := DFunLike.congr_fun (hg.unique (ht'.congr_of_eventuallyEq
    (hs.mono fun _ hq => hq.2))) (u, v)
  have hw := (norm_normalize_tangent hn hv).2
  rw [hF.fderiv] at ho
  change ⟪directionInverse N (a p), fderiv ℝ (directionInverse N) p
    (u, fderiv ℝ (normalize : V → V) n v)⟫ = 0 at ho
  change fderiv ℝ N (x, directionInverse N (a p))
    (u, fderiv ℝ (directionInverse N) p (u, fderiv ℝ (normalize : V → V) n v)) =
    fderiv ℝ (normalize : V → V) n v at hh
  rw [heq, hw] at ho hh
  exact ⟨ho, hh⟩


end Joint

section Chart

variable {X D A : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {N : X × V → V} {Φ : D → X} {d : D} {a : A} {E : A → V}

/-- Pull the direction map back to surface or boundary coordinates and
a sphere chart. This gives the angular injectivity used by
`regular_tangency_lift` and `boundary_sard_derivative`. -/
theorem direction_chart_injective (hN : DifferentiableAt ℝ N (Φ d, E a))
    (hΦ : DifferentiableAt ℝ Φ d) (hE : DifferentiableAt ℝ E a)
    (hu : ∀ᶠ b in 𝓝 a, ‖E b‖ = 1) (hi : Function.Injective (fderiv ℝ E a))
    (hb : directionError (N ∘ Prod.mk (Φ d)) (E a) < 1) :
    Function.Injective (fun w => fderiv ℝ (fun q : D × A => N (Φ q.1, E q.2)) (d, a) (0, w)) := by
  let f := N ∘ Prod.mk (Φ d)
  have hf := hN.hasFDerivAt.comp (E a)
    ((hasFDerivAt_const (𝕜 := ℝ) (Φ d) _).prodMk (hasFDerivAt_id _))
  have hd := hN.hasFDerivAt.comp (d, a) (f := fun q : D × A => (Φ q.1, E q.2))
    ((hΦ.hasFDerivAt.comp _ (f := Prod.fst) hasFDerivAt_fst).prodMk
      (hE.hasFDerivAt.comp _ (f := Prod.snd) hasFDerivAt_snd))
  have ht := radialDirection_derivative_injective hf.differentiableAt hu.self_of_nhds hb
  have he (w : A) : fderiv ℝ (radialDirection f) (E a) (fderiv ℝ E a w) =
      fderiv ℝ (fun q : D × A => N (Φ q.1, E q.2)) (d, a) (0, w) := by
    rw [radialDirection_tangent hf.differentiableAt hu.self_of_nhds
      (derivative_unit_orthogonal hE hu w)]
    erw [hf.fderiv, hd.fderiv]
    change fderiv ℝ N (Φ d, E a) (0, fderiv ℝ E a w) =
      fderiv ℝ N (Φ d, E a) (fderiv ℝ Φ d 0, fderiv ℝ E a w)
    rw [map_zero]
  intro v w h
  exact hi (ht ((he v).trans (h.trans (he w).symm)))

end Chart

end RemovableSingularityLean.FiniteGenus
