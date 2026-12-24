/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.FiniteGenus.Levels
public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.FiniteGenus.Saddles
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regular tangencies to comparison disks

§3. All derivatives are taken in local coordinates.
The surface normal may have either sign. The Hessian at a critical point
is computed by differentiating the restriction of the fixed leaf function.
-/

public section

open Set Filter Topology NormedSpace
open scoped RealInnerProductSpace

namespace RemovableSingularityLean.FiniteGenus

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- Unit-valued maps have derivative in the tangent hyperplane. -/
theorem derivative_unit_orthogonal {f : E → A} {p : E}
    (hd : DifferentiableAt ℝ f p) (hu : ∀ᶠ q in 𝓝 p, ‖f q‖ = 1) (w : E) :
    ⟪f p, fderiv ℝ f p w⟫ = 0 := by
  have he : (fun q => ⟪f q, f q⟫) =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
    hu.mono fun q h => by simp only [real_inner_self_eq_norm_sq, h, one_pow]
  have h := DFunLike.congr_fun ((hd.hasFDerivAt.inner ℝ hd.hasFDerivAt).unique
    ((hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq he)) w
  change ⟪f p, fderiv ℝ f p w⟫ + ⟪fderiv ℝ f p w, f p⟫ = 0 at h
  rw [real_inner_comm (f p)] at h
  linarith

/-- The parameter derivative is injective once its deviation from the
reference chart is less than the lower Lipschitz bound of the chart differential. -/
theorem angular_derivative_injective {L M : E →L[ℝ] A} {c : ℝ}
    (he : ∀ v, c * ‖v‖ ≤ ‖L v‖) (hc : ‖M - L‖ < c) : Function.Injective M := by
  suffices hk : ∀ v, M v = 0 → v = 0 by
    exact fun v w h => sub_eq_zero.mp (hk (v - w) (by rw [map_sub, h, sub_self]))
  intro v hv
  by_contra hn
  have hh := (M - L).le_opNorm v
  rw [sub_apply, hv, zero_sub, norm_neg] at hh
  exact (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr hn)).not_ge ((he v).trans hh)

section Lift

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] in
private theorem radial_kernel {L : E →L[ℝ] A} {n : A} (hn : ‖n‖ = 1)
    (ht : ∀ w, ⟪n, L w⟫ = 0) (hi : Function.Injective L)
    {w : E} {r : ℝ} (hz : L w + r • n = 0) : w = 0 ∧ r = 0 := by
  have hr := congrArg (fun y => ⟪n, y⟫) hz
  simp only [inner_add_right, ht, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one, zero_add, inner_zero_right] at hr
  rw [hr, zero_smul, add_zero] at hz
  exact ⟨hi (hz.trans (map_zero L).symm), hr⟩

private theorem tangent_lift {J : E →L[ℝ] A} {n : A}
    (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (hn : ‖n‖ = 1) (ht : ∀ w, ⟪n, J w⟫ = 0) (hi : Function.Injective J)
    {y : A} (hy : ⟪n, y⟫ = 0) : ∃ w, J w = y := by
  let L := J.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight n)
  have hiL : Function.Injective L := by
    intro v w h
    have hz : L (v - w) = 0 := by rw [map_sub, h, sub_self]
    have hk := radial_kernel hn ht hi (w := (v - w).1) (r := (v - w).2) hz
    exact sub_eq_zero.mp (Prod.ext hk.1 hk.2)
  have ho : Function.Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod, Module.finrank_self, hdim])).mp hiL
  obtain ⟨⟨w, r⟩, hw⟩ := ho y
  change J w + r • n = y at hw
  rw [← hw, inner_add_right, ht, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one, zero_add] at hy
  rw [hy, zero_smul, add_zero] at hw
  exact ⟨w, hw⟩

/-- The angular derivative covers the tangent plane. Appending the radial
direction promotes the injective derivative to a square isomorphism. -/
theorem angular_derivative_lift {f : E → A} {d : E}
    (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (hf : DifferentiableAt ℝ f d) (hu : ∀ᶠ b in 𝓝 d, ‖f b‖ = 1)
    (hi : Function.Injective (fderiv ℝ f d)) {y : A} (hy : ⟪f d, y⟫ = 0) :
    ∃ w, fderiv ℝ f d w = y :=
  tangent_lift hdim hu.self_of_nhds (derivative_unit_orthogonal hf hu) hi hy

/-- A sphere chart centered at d supplies the contractive lift required
for the zero-height estimate in norm_direction_derivative_on_zero_height. -/
theorem centered_direction_lift {e : E → A} {d : E}
    (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (he : DifferentiableAt ℝ e d) (hu : ∀ᶠ b in 𝓝 d, ‖e b‖ = 1)
    (hc : ∀ v, ‖v‖ ≤ ‖fderiv ℝ e d v‖) :
    ∀ y, ⟪e d, y⟫ = 0 → ∃ w, fderiv ℝ e d w = y ∧ ‖w‖ ≤ ‖y‖ := by
  have hi : Function.Injective (fderiv ℝ e d) := by
    intro v w h
    have hh := hc (v - w)
    rw [map_sub, h, sub_self, norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  intro y hy
  obtain ⟨w, rfl⟩ := angular_derivative_lift hdim he hu hi hy
  exact ⟨w, rfl, hc w⟩

/-- A local C¹ branch of the tangency map near any matching pair.
The radial variable is eliminated by unit length and positivity. The
last conclusion also rules out extra nearby branches. -/
theorem local_tangency_branch {N : E × E → A} {n : E → A} {x d : E}
    (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (hN : ContDiffAt ℝ 1 N (x, d)) (hn : ContDiffAt ℝ 1 n x)
    (hu : ∀ᶠ q in 𝓝 (x, d), ‖N q‖ = 1) (hv : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1)
    (ht : N (x, d) = n x)
    (hi : Function.Injective (fun w => fderiv ℝ N (x, d) (0, w))) :
    ∃ F : E → E, ContDiffAt ℝ 1 F x ∧ F x = d ∧
      (∀ᶠ y in 𝓝 x, N (y, F y) = n y) ∧
      ∀ᶠ q in 𝓝 (x, d), N q = n q.1 → F q.1 = q.2 := by
  let p := ((x, d), (1 : ℝ))
  let H : (E × E) × ℝ → E × A := fun w => (w.1.1, w.2 • N w.1)
  have hc : ContDiffAt ℝ 1 H p := contDiffAt_fst.fst.prodMk
    (contDiffAt_snd.smul (hN.comp p (f := Prod.fst) contDiffAt_fst))
  have hd := hasFDerivAt_fst.fst.prodMk (hasFDerivAt_snd.fun_smul
    ((hN.differentiableAt one_ne_zero).hasFDerivAt.comp p (f := Prod.fst) hasFDerivAt_fst))
  let L := (fderiv ℝ N (x, d)).comp (ContinuousLinearMap.inr ℝ E E)
  have hL (w : E) : ⟪N (x, d), L w⟫ = 0 :=
    derivative_unit_orthogonal (hN.differentiableAt one_ne_zero) hu (0, w)
  have hiH : Function.Injective (fderiv ℝ H p) := by
    suffices hk : ∀ v, fderiv ℝ H p v = 0 → v = 0 by
      exact fun v w h => sub_eq_zero.mp (hk (v - w) (by rw [map_sub, h, sub_self]))
    rintro ⟨⟨a, b⟩, r⟩ h
    unfold H at h
    erw [hd.fderiv] at h
    have ha : a = 0 := congrArg Prod.fst h
    subst a
    have hb : (1 : ℝ) • L b + r • N (x, d) = 0 := congrArg Prod.snd h
    rw [one_smul] at hb
    obtain ⟨rfl, rfl⟩ := radial_kernel hu.self_of_nhds hL hi hb
    rfl
  let J := (fderiv ℝ H p).toLinearMap
  have hb : Function.Bijective J :=
    ⟨hiH, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp only [Module.finrank_prod, Module.finrank_self, hdim, add_assoc])).mp hiH⟩
  let B := (LinearEquiv.ofBijective J hb).toContinuousLinearEquiv
  have hB : HasFDerivAt H (B : (E × E) × ℝ →L[ℝ] E × A) p :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hs := hc.hasStrictFDerivAt hB one_ne_zero
  let G := hc.localInverse hB one_ne_zero
  let g : E → (E × E) × ℝ := fun y => G (y, n y)
  have hHp : H p = (x, n x) := by simp [H, p, ht]
  have hg : ContDiffAt ℝ 1 g x := by
    have h := hc.to_localInverse hB one_ne_zero
    rw [hHp] at h
    exact h.comp x (f := fun y => (y, n y)) (contDiffAt_id.prodMk hn)
  have hgp : g x = p := by
    unfold g G
    rw [← hHp]
    exact hc.localInverse_apply_image hB one_ne_zero
  refine ⟨fun y => (g y).1.2, hg.fst.snd, congrArg (fun w => w.1.2) hgp, ?_, ?_⟩
  · have hh : ∀ᶠ z in 𝓝 (x, n x), H (G z) = z := by
      rw [← hHp]
      exact hs.eventually_right_inverse
    have hg' : Tendsto g (𝓝 x) (𝓝 p) := hgp ▸ hg.continuousAt.tendsto
    have huv : ∀ᶠ y in 𝓝 x, ‖N (g y).1‖ = 1 :=
      ((continuous_fst.tendsto p).comp hg').eventually hu
    have hpos : ∀ᶠ y in 𝓝 x, 0 < (g y).2 :=
      ((continuous_snd.tendsto p).comp hg').eventually (lt_mem_nhds zero_lt_one)
    filter_upwards [hv, huv, hpos,
      (continuousAt_id.prodMk hn.continuousAt).eventually hh] with y hy hy' hr hr'
    have h₁ : (g y).1.1 = y := congrArg Prod.fst hr'
    have h₂ : (g y).2 • N (g y).1 = n y := congrArg Prod.snd hr'
    have h₃ := congrArg norm h₂
    rw [norm_smul, Real.norm_of_nonneg hr.le, hy', hy, mul_one] at h₃
    rw [h₃, one_smul] at h₂
    have hq : (y, (g y).1.2) = (g y).1 := Prod.ext h₁.symm rfl
    exact (congrArg N hq).trans h₂
  · have hh : ∀ᶠ w in 𝓝 p, G (H w) = w := hs.eventually_left_inverse
    filter_upwards [(continuous_id.prodMk (continuous_const (y := (1 : ℝ))) |>.tendsto
      (x, d)).eventually hh] with q hq h
    change G (q.1, (1 : ℝ) • N q) = (q, 1) at hq
    rw [one_smul, h] at hq
    exact congrArg (fun w => w.1.2) hq

end Lift

section Projection

variable {N : E × E → A} {n : E → A} {F : E → E} {x : E}

/-- The tangent projection at a meeting of the two unit fields has
differential equal to the difference of the differentials. -/
theorem projection_derivative {m : E → A} (hm : DifferentiableAt ℝ m x)
    (hn : DifferentiableAt ℝ n x) (hu : ∀ᶠ y in 𝓝 x, ‖m y‖ = 1)
    (hv : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) (ht : m x = n x) :
    let X := fun y => m y - ⟪m y, n y⟫ • n y
    X x = 0 ∧ HasFDerivAt X (fderiv ℝ m x - fderiv ℝ n x) x := by
  have hd : HasFDerivAt (fun y => ⟪m y, n y⟫) (0 : E →L[ℝ] ℝ) x := by
    have hh := hm.hasFDerivAt.inner ℝ hn.hasFDerivAt
    convert hh using 1
    ext w
    change 0 = ⟪m x, fderiv ℝ n x w⟫ + ⟪fderiv ℝ m x w, n x⟫
    have h := derivative_unit_orthogonal hm hu w
    rw [ht] at h
    rw [ht, derivative_unit_orthogonal hn hv, real_inner_comm (n x), h, add_zero]
  have h₁ : ⟪m x, n x⟫ = 1 := by rw [ht, real_inner_self_eq_norm_sq, hv.self_of_nhds, one_pow]
  constructor
  · change m x - ⟪m x, n x⟫ • n x = 0
    rw [h₁, one_smul, ht, sub_self]
  · have hh := hm.hasFDerivAt.fun_sub (hd.fun_smul hn.hasFDerivAt)
    simpa only [h₁, one_smul, ContinuousLinearMap.zero_smulRight, add_zero] using hh

/-- Differentiate the tangency relation along a branch F. At fixed
direction the projected normal has the negative angular derivative
composed with dF. This identity does not use second derivatives of u. -/
theorem tangency_projection_derivative
    (hN : DifferentiableAt ℝ N (x, F x)) (hn : DifferentiableAt ℝ n x)
    (hF : DifferentiableAt ℝ F x)
    (hu : ∀ᶠ q in 𝓝 (x, F x), ‖N q‖ = 1) (hv : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1)
    (ht : ∀ᶠ y in 𝓝 x, N (y, F y) = n y) :
    let X := fun y => N (y, F x) - ⟪N (y, F x), n y⟫ • n y
    X x = 0 ∧ DifferentiableAt ℝ X x ∧
      ∀ w, fderiv ℝ X x w = -fderiv ℝ N (x, F x) (0, fderiv ℝ F x w) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hj := hi.prodMk (hasFDerivAt_const (F x) x)
  have hm := hN.hasFDerivAt.comp x hj
  obtain ⟨hz, hd⟩ := projection_derivative (m := fun y => N (y, F x))
    hm.differentiableAt hn (hj.continuousAt.eventually hu) hv ht.self_of_nhds
  refine ⟨hz, hd.differentiableAt, fun w => ?_⟩
  have hg : N ∘ (fun y => (y, F y)) =ᶠ[𝓝 x] n := ht
  have h := (hN.hasFDerivAt.comp x (hi.prodMk hF.hasFDerivAt)).unique
    (hn.hasFDerivAt.congr_of_eventuallyEq hg)
  have hw : fderiv ℝ N (x, F x) (w, fderiv ℝ F x w) = fderiv ℝ n x w := DFunLike.congr_fun h w
  rw [show (w, fderiv ℝ F x w) = (w, 0) + (0, fderiv ℝ F x w) by simp, map_add] at hw
  rw [hd.fderiv, sub_apply, ← hw]
  erw [hm.fderiv]
  change fderiv ℝ N (x, F x) (w, 0) - _ = _
  rw [sub_add_cancel_left]

end Projection

section Leaf

variable [CompleteSpace A] {Φ : E → A} {x : E} {ℓ : ℝ → A → ℝ}
  {m n : E → A} {u : E → ℝ}

/-- The fixed and moving leaf gradients agree to first order at a
critical point of the surface height, without assuming that height is C². -/
theorem freeze_leaf_gradient (hu : HasFDerivAt u (0 : E →L[ℝ] ℝ) x)
    (hg : DifferentiableAt ℝ (fun p : E × ℝ => gradient (ℓ p.2) (Φ p.1)) (x, u x)) :
    HasFDerivAt (fun y => gradient (ℓ (u y)) (Φ y))
      (fderiv ℝ (fun y => gradient (ℓ (u x)) (Φ y)) x) x := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hf := hg.hasFDerivAt.comp x (hi.prodMk (hasFDerivAt_const (u x) x))
  erw [hf.fderiv]
  exact hg.hasFDerivAt.comp x (hi.prodMk hu)

private theorem paired_hessian
    (hΦ : ContDiffAt ℝ 2 Φ x) (hℓ : ContDiffAt ℝ 2 (ℓ (u x)) (Φ x))
    (hu : HasFDerivAt u (0 : E →L[ℝ] ℝ) x)
    (hg : DifferentiableAt ℝ (fun p : E × ℝ => gradient (ℓ p.2) (Φ p.1)) (x, u x))
    (w v : E) :
    fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ Φ)) x w v =
      fderiv ℝ (fun y => ⟪gradient (ℓ (u y)) (Φ y), fderiv ℝ Φ y v⟫) x w := by
  have hc := (hℓ.comp x hΦ).fderiv_right (m := 1) (by norm_num)
  have he : (fun y => fderiv ℝ (ℓ (u x) ∘ Φ) y v) =ᶠ[𝓝 x]
      fun y => ⟪gradient (ℓ (u x)) (Φ y), fderiv ℝ Φ y v⟫ := by
    filter_upwards [hΦ.eventually (by simp), hΦ.continuousAt.eventually (hℓ.eventually (by simp))]
      with y h h'
    rw [fderiv_comp _ (h'.differentiableAt (by norm_num)) (h.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply, inner_gradient_left]
  have hi := hasFDerivAt_const (𝕜 := ℝ) v x
  have hj := ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply hi
  have hh := (hc.differentiableAt one_ne_zero).hasFDerivAt.clm_apply hi
  have hf := (hg.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (u x) x))).differentiableAt
  simp only [Function.comp_def, id_eq] at hf
  have hm := (freeze_leaf_gradient hu hg).inner ℝ hj
  have hs := hf.hasFDerivAt.inner ℝ hj
  have heq := DFunLike.congr_fun (hh.unique (hs.congr_of_eventuallyEq he)) w
  rw [hm.fderiv]
  simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
    zero_add, ContinuousLinearMap.flip_apply] using heq

/-- Pair the derivative of the actual tangential projection with the
chart frame. At a critical point the ordinary second differential of the
restricted fixed leaf equals its intrinsic Hessian in this frame. -/
theorem projected_field_hessian
    (hΦ : ContDiffAt ℝ 2 Φ x) (hℓ : ContDiffAt ℝ 2 (ℓ (u x)) (Φ x))
    (hu : HasFDerivAt u (0 : E →L[ℝ] ℝ) x)
    (hg : DifferentiableAt ℝ (fun p : E × ℝ => gradient (ℓ p.2) (Φ p.1)) (x, u x))
    (hne : gradient (ℓ (u x)) (Φ x) ≠ 0)
    (hm : ∀ᶠ y in 𝓝 x, m y = normalize (gradient (ℓ (u y)) (Φ y)))
    (ht : ∀ᶠ y in 𝓝 x, ∀ v, ⟪n y, fderiv ℝ Φ y v⟫ = 0)
    (hX : DifferentiableAt ℝ (fun y => m y - ⟪m y, n y⟫ • n y) x)
    (hz : m x - ⟪m x, n x⟫ • n x = 0) (w v : E) :
    fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ Φ)) x w v =
      ‖gradient (ℓ (u x)) (Φ x)‖ *
        ⟪fderiv ℝ (fun y => m y - ⟪m y, n y⟫ • n y) x w, fderiv ℝ Φ x v⟫ := by
  let G := fun y => gradient (ℓ (u y)) (Φ y)
  let X := fun y => m y - ⟪m y, n y⟫ • n y
  have he : (fun y => ⟪G y, fderiv ℝ Φ y v⟫) =ᶠ[𝓝 x]
      fun y => ‖G y‖ * ⟪X y, fderiv ℝ Φ y v⟫ := by
    filter_upwards [hm, ht] with y hy hy'
    change ⟪G y, fderiv ℝ Φ y v⟫ =
      ‖G y‖ * ⟪m y - ⟪m y, n y⟫ • n y, fderiv ℝ Φ y v⟫
    rw [inner_sub_left, real_inner_smul_left, hy', mul_zero, sub_zero, ← real_inner_smul_left]
    change m y = normalize (G y) at hy
    rw [hy, norm_smul_normalize]
  have hj := ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hnorm := ((freeze_leaf_gradient hu hg).differentiableAt.norm ℝ hne).hasFDerivAt
  have hd := hnorm.fun_mul (hX.hasFDerivAt.inner ℝ hj)
  rw [paired_hessian hΦ hℓ hu hg w v, he.fderiv_eq, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, hz, inner_zero_left, zero_add, zero_mul,
    add_zero]

end Leaf

section Saddle

variable {N : E × E → A} {n : E → A} {F : E → E} {x : E} {Φ : E → A}
  {ℓ : ℝ → A → ℝ} {u : E → ℝ}

/-- The identity of §3, paired with any chart vector. The
height and the leaf family have the direction fixed at F x. -/
theorem tangency_hessian [CompleteSpace A]
    (hN : DifferentiableAt ℝ N (x, F x)) (hn : DifferentiableAt ℝ n x)
    (hF : DifferentiableAt ℝ F x)
    (h1 : ∀ᶠ q in 𝓝 (x, F x), ‖N q‖ = 1) (h2 : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1)
    (hbranch : ∀ᶠ y in 𝓝 x, N (y, F y) = n y)
    (hΦ : ContDiffAt ℝ 2 Φ x) (hℓ : ContDiffAt ℝ 2 (ℓ (u x)) (Φ x))
    (hu : HasFDerivAt u (0 : E →L[ℝ] ℝ) x)
    (hg : DifferentiableAt ℝ (fun p : E × ℝ => gradient (ℓ p.2) (Φ p.1)) (x, u x))
    (hne : gradient (ℓ (u x)) (Φ x) ≠ 0)
    (hm : ∀ᶠ y in 𝓝 x, N (y, F x) = normalize (gradient (ℓ (u y)) (Φ y)))
    (ht : ∀ᶠ y in 𝓝 x, ∀ v, ⟪n y, fderiv ℝ Φ y v⟫ = 0) (w v : E) :
    fderiv ℝ (fderiv ℝ (ℓ (u x) ∘ Φ)) x w v =
      -‖gradient (ℓ (u x)) (Φ x)‖ *
        ⟪fderiv ℝ N (x, F x) (0, fderiv ℝ F x w), fderiv ℝ Φ x v⟫ := by
  obtain ⟨hz, hd, he⟩ := tangency_projection_derivative hN hn hF h1 h2 hbranch
  rw [projected_field_hessian (m := fun y => N (y, F x)) hΦ hℓ hu hg hne hm ht hd hz,
    he, inner_neg_left, neg_mul, mul_neg]

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem matrix_nonsingular {H : E →L[ℝ] E →L[ℝ] ℝ} (b : Module.Basis (Fin 2) ℝ E)
    (hk : ∀ v, (∀ w, H w v = 0) → v = 0) :
    (Matrix.of fun i j => H (b i) (b j)).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let v := ∑ i, c i • b i
  have hb (i : Fin 2) : H (b i) v = 0 := by
    have hz := congrFun hv i
    simpa only [v, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, mul_comm] using hz
  have he : v = 0 := by
    refine hk v ?_
    intro w
    calc
      _ = H (∑ i, b.repr w i • b i) v := by rw [b.sum_repr]
      _ = 0 := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, hb, smul_zero, Finset.sum_const_zero]
  exact hc (funext (Fintype.linearIndependent_iff.mp b.linearIndependent c he))

/-- The angular derivative followed backwards along a regular tangency
branch reaches every surface tangent vector. -/
theorem regular_tangency_lift [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (hN : DifferentiableAt ℝ N (x, F x)) (h1 : ∀ᶠ q in 𝓝 (x, F x), ‖N q‖ = 1)
    (hi : Function.Injective (fun w => fderiv ℝ N (x, F x) (0, w)))
    (hr : (fderiv ℝ F x).det ≠ 0) {y : A} (hy : ⟪N (x, F x), y⟫ = 0) :
    ∃ w, fderiv ℝ N (x, F x) (0, fderiv ℝ F x w) = y := by
  have hj := (hasFDerivAt_const (𝕜 := ℝ) x (F x)).prodMk (hasFDerivAt_id _)
  have hd := hN.hasFDerivAt.comp (F x) hj
  have hi' : Function.Injective (fderiv ℝ (N ∘ Prod.mk x) (F x)) := by
    rw [hd.fderiv]
    exact hi
  obtain ⟨a, ha⟩ := angular_derivative_lift hdim hd.differentiableAt
    (hj.continuousAt.eventually h1) hi' hy
  rw [hd.fderiv] at ha
  obtain ⟨w, hw⟩ := ((fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero hr).surjective a
  exact ⟨w, by rw [show fderiv ℝ F x w = a from hw]; exact ha⟩

/-- A regular preimage gives a genuine saddle. H is the coordinate
Hessian of the restricted leaf. Supply the pairing formula from
tangency_hessian and the elliptic trace equation on the common leaf. -/
theorem regular_tangency_det_neg [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (hN : DifferentiableAt ℝ N (x, F x)) (h1 : ∀ᶠ q in 𝓝 (x, F x), ‖N q‖ = 1)
    (hi : Function.Injective (fun w => fderiv ℝ N (x, F x) (0, w)))
    (hr : (fderiv ℝ F x).det ≠ 0) (ht : ∀ v, ⟪N (x, F x), fderiv ℝ Φ x v⟫ = 0)
    (himm : Function.Injective (fderiv ℝ Φ x)) {c : ℝ} (hc : 0 < c)
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hH : ∀ w v, fderiv ℝ (fderiv ℝ f) x w v =
      -c * ⟪fderiv ℝ N (x, F x) (0, fderiv ℝ F x w), fderiv ℝ Φ x v⟫)
    (b : Module.Basis (Fin 2) ℝ E) (P : Mat₂)
    (hdiag₀ : 0 < P 0 0) (hdiag₁ : 0 < P 1 1) (hdet : 0 < P.det)
    (hsymP : P 1 0 = P 0 1) :
    let H := Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) x (b i) (b j)
    (P * H).trace = 0 → H.det < 0 := by
  intro H htr
  have hs : H 1 0 = H 0 1 :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (b 1) (b 0)
  refine det_neg_of_elliptic_trace_zero P H hdiag₀ hdiag₁ hdet hsymP hs ?_ ?_
  · rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hs] at htr
    rw [hs]
    linarith
  · apply matrix_nonsingular b
    intro v hv
    obtain ⟨w, hw⟩ := regular_tangency_lift hdim hN h1 hi hr (ht v)
    have h := hv w
    rw [hH, hw] at h
    exact himm ((inner_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (neg_ne_zero.mpr hc.ne'))).trans (map_zero _).symm)

end Saddle

/-- §3. Pair the field differential with the chart basis. In an
orthonormal frame this is the transpose of its tangent matrix. The sign
of the determinant is unchanged for either sign of the superlevel cut. -/
theorem signed_projection_det_neg {X Φ : E → A} {x : E} {f : E → ℝ}
    (b : Module.Basis (Fin 2) ℝ E) {c ε : ℝ} (hc : 0 < c) (hε : ε ≠ 0)
    (hX : DifferentiableAt ℝ X x)
    (hp : ∀ w v, fderiv ℝ (fderiv ℝ f) x w v =
      c * ⟪fderiv ℝ X x w, fderiv ℝ Φ x v⟫)
    (hh : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) x (b i) (b j)).det < 0) :
    (Matrix.of fun i j =>
      ⟪fderiv ℝ (fun y => (-ε) • X y) x (b i), fderiv ℝ Φ x (b j)⟫).det < 0 := by
  have he : (Matrix.of fun i j =>
      ⟪fderiv ℝ (fun y => (-ε) • X y) x (b i), fderiv ℝ Φ x (b j)⟫) =
      (-ε / c) • Matrix.of fun i j => fderiv ℝ (fderiv ℝ f) x (b i) (b j) := by
    ext i j
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, hp,
      (hX.hasFDerivAt.fun_const_smul (-ε)).fderiv, smul_apply, real_inner_smul_left,
      smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  rw [he, Matrix.det_smul, Fintype.card_fin]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr hε) hc.ne')) hh

section Height

variable [CompleteSpace A] {u : A × E → ℝ} {Φ : E → A} {x d : E}

/-- Tangency to the normalized spatial gradient is criticality of the
restricted height. This supplies the stationary label for freeze_leaf_gradient. -/
theorem critical_height_of_tangency
    (hu : DifferentiableAt ℝ u (Φ x, d)) (hΦ : DifferentiableAt ℝ Φ x)
    (ht : ∀ w, ⟪normalize (gradient (fun y => u (y, d)) (Φ x)), fderiv ℝ Φ x w⟫ = 0) :
    HasFDerivAt (fun y => u (Φ y, d)) (0 : E →L[ℝ] ℝ) x := by
  have hd : DifferentiableAt ℝ (fun y => u (y, d)) (Φ x) :=
    (hu.hasFDerivAt.comp (Φ x)
      ((hasFDerivAt_id (Φ x)).prodMk (hasFDerivAt_const d _))).differentiableAt
  have h := hd.hasFDerivAt.comp x hΦ.hasFDerivAt
  convert h using 1
  · rfl
  ext w
  rw [zero_apply, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  simpa only [real_inner_smul_left, ht w, mul_zero] using
    (congrArg (fun z => ⟪z, fderiv ℝ Φ x w⟫)
      (norm_smul_normalize (gradient (fun y => u (y, d)) (Φ x))))

/-- The derivative data used by ae_regular_nonzero_height, obtained
from the actual ambient height and the estimate on its zero level. -/
theorem height_sard_derivative
    (hu : DifferentiableAt ℝ u (Φ x, d)) (hΦ : DifferentiableAt ℝ Φ x)
    (ht : ∀ w, ⟪normalize (gradient (fun y => u (y, d)) (Φ x)), fderiv ℝ Φ x w⟫ = 0)
    (hx : Φ x ≠ 0) (hl : ‖Φ x‖ / 2 ≤ ‖fderiv ℝ (fun e => u (Φ x, e)) d‖) :
    ∃ D : E × E →L[ℝ] ℝ, HasFDerivAt (fun p => u (Φ p.1, p.2)) D (x, d) ∧
      (∀ w, D (w, 0) = 0) ∧ ∃ w, D (0, w) ≠ 0 := by
  have hd := hu.hasFDerivAt.comp (x, d) (f := fun p : E × E => (Φ p.1, p.2))
    ((hΦ.hasFDerivAt.comp (x, d) (f := Prod.fst) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  refine ⟨_, hd, ?_, ?_⟩
  · intro w
    have hh := hd.comp x (f := fun y => (y, d))
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const d _))
    have hcrit := critical_height_of_tangency (u := u) (Φ := Φ) hu hΦ ht
    exact DFunLike.congr_fun (hh.unique hcrit) w
  · have hh := hu.hasFDerivAt.comp d ((hasFDerivAt_const (Φ x) _).prodMk (hasFDerivAt_id d))
    by_contra! h
    have hz : fderiv ℝ (fun e => u (Φ x, e)) d = 0 := by
      erw [hh.fderiv]
      ext w
      have h' : fderiv ℝ u (Φ x, d) (fderiv ℝ Φ x 0, w) = 0 := h w
      rw [map_zero] at h'
      exact h'
    rw [hz, norm_zero] at hl
    exact (half_pos (norm_pos_iff.mpr hx)).not_ge hl

end Height

section Boundary

variable {γ : ℝ → A} {T : ℝ → A} {s : ℝ} {d : E}

/-- Along the boundary the derivative of the height is a positive
multiple of Q, the tangential component of its normalized gradient. -/
theorem critical_boundary_iff [CompleteSpace A] {u : A → ℝ}
    (hu : DifferentiableAt ℝ u (γ s)) (hγ : HasDerivAt γ (T s) s)
    (hne : gradient u (γ s) ≠ 0) :
    deriv (u ∘ γ) s = 0 ↔ ⟪normalize (gradient u (γ s)), T s⟫ = 0 := by
  rw [(hu.hasFDerivAt.comp_hasDerivAt s hγ).deriv, ← inner_gradient_left,
    NormedSpace.normalize, real_inner_smul_left, mul_eq_zero]
  simp [hne]

/-- At each zero the boundary tangent itself lifts through the angular
differential. Its pairing with that lift is strictly positive, providing
the exact nonzero parameter derivative required by ae_simple_boundary_zeros. -/
theorem boundary_sard_derivative [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    {N : ℝ × E → A} (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (hN : DifferentiableAt ℝ N (s, d))
    (h1 : ∀ᶠ q in 𝓝 (s, d), ‖N q‖ = 1)
    (hi : Function.Injective (fun w => fderiv ℝ N (s, d) (0, w)))
    (hT : DifferentiableAt ℝ T s) (hne : T s ≠ 0) (hz : ⟪N (s, d), T s⟫ = 0) :
    ∃ D : ℝ × E →L[ℝ] ℝ, HasFDerivAt (fun q => ⟪N q, T q.1⟫) D (s, d) ∧
      ∃ w, D (0, w) ≠ 0 := by
  have hj := (hasFDerivAt_const (𝕜 := ℝ) s d).prodMk (hasFDerivAt_id _)
  have hd := hN.hasFDerivAt.comp d hj
  have hi' : Function.Injective (fderiv ℝ (N ∘ Prod.mk s) d) := by
    rw [hd.fderiv]
    exact hi
  obtain ⟨w, hw⟩ := angular_derivative_lift hdim hd.differentiableAt
    (hj.continuousAt.eventually h1) hi' hz
  rw [hd.fderiv] at hw
  change fderiv ℝ N (s, d) (0, w) = T s at hw
  refine ⟨_, hN.hasFDerivAt.inner ℝ (hT.hasFDerivAt.comp (s, d)
    (f := Prod.fst) hasFDerivAt_fst), w, ?_⟩
  change ⟪N (s, d), fderiv ℝ T s 0⟫ + ⟪fderiv ℝ N (s, d) (0, w), T s⟫ ≠ 0
  rw [map_zero, inner_zero_right, zero_add, hw]
  exact mt inner_self_eq_zero.mp hne

end Boundary

section Disk

open InnerProductSpace

variable [CompleteSpace A] {u : A × E → ℝ} {e : E → A} {W : (A × E) × ℝ → ℝ}
  {Φ : E → A} {x d : E}

private theorem graph_conormal {a : A} {v : A → ℝ} {y : A} (hv : DifferentiableAt ℝ v y) :
    gradient (fun z => ⟪a, z⟫ - v z) y = a - gradient v y := by
  have hh : HasFDerivAt (fun z => ⟪a, z⟫) (toDual ℝ A a) y := (toDual ℝ A a).hasFDerivAt
  rw [gradient, (hh.fun_sub hv.hasFDerivAt).fderiv, map_sub,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Apply the gradient formula for implicit heights to the actual
defining functions of the moving graphs. Both the label and the
unnormalized conormal are differentiated only once. -/
theorem implicit_disk_conormal
    (hΦ : DifferentiableAt ℝ Φ x) (hu : ContDiffAt ℝ 1 u (Φ x, d))
    (hW : ∀ᶠ p in 𝓝 (Φ x, d), DifferentiableAt ℝ W (p, u p) ∧
      0 < fderiv ℝ W (p, u p) (0, 1) ∧ W (p, u p) = ⟪e p.2, p.1⟫)
    (hy : ∀ᶠ p in 𝓝 (Φ x, u (Φ x, d)), DifferentiableAt ℝ
      (fun z => W ((z, d), p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun p : A × ℝ => fderiv ℝ
      (fun z => W ((z, d), p.2)) p.1) (Φ x, u (Φ x, d))) :
    let ℓ := fun t y => ⟪e d, y⟫ - W ((y, d), t)
    let a := fun y => u (Φ y, d)
    ℓ (a x) (Φ x) = 0 ∧
    DifferentiableAt ℝ (fun p : E × ℝ => gradient (ℓ p.2) (Φ p.1)) (x, a x) ∧
    ∀ᶠ y in 𝓝 x, normalize (gradient (fun z => u (z, d)) (Φ y)) =
      normalize (gradient (ℓ (a y)) (Φ y)) := by
  let ℓ := fun t y => ⟪e d, y⟫ - W ((y, d), t)
  let a := fun y => u (Φ y, d)
  have he : (fun p : A × ℝ => gradient (ℓ p.2) p.1) =ᶠ[𝓝 (Φ x, a x)]
      fun p => e d - gradient (fun z => W ((z, d), p.2)) p.1 :=
    hy.mono fun _ h => graph_conormal h
  have hc : DifferentiableAt ℝ (fun p : A × ℝ => gradient (ℓ p.2) p.1) (Φ x, a x) := by
    have hh := (toDual ℝ A).symm.hasFDerivAt.comp (Φ x, a x) hg.hasFDerivAt
    exact ((hasFDerivAt_const (e d) _).fun_sub hh).differentiableAt.congr_of_eventuallyEq he
  refine ⟨sub_eq_zero.mpr hW.self_of_nhds.2.2.symm,
    hc.comp (x, a x) (f := fun p : E × ℝ => (Φ p.1, p.2))
      ((hΦ.comp (x, a x) (f := Prod.fst) differentiableAt_fst).prodMk differentiableAt_snd), ?_⟩
  have hi : ContinuousAt (fun y => (Φ y, d)) x := hΦ.continuousAt.prodMk continuousAt_const
  have ha : ContinuousAt a x := hu.continuousAt.comp (f := fun y => (Φ y, d)) hi
  filter_upwards [hi.eventually (hu.eventually (by norm_num)),
    hi.eventually (eventually_eventually_nhds.mpr hW),
    (hΦ.continuousAt.prodMk ha).eventually he] with y hu' hw he'
  obtain ⟨hw', hp, _⟩ := hw.self_of_nhds
  change gradient (ℓ (a y)) (Φ y) = _ at he'
  change normalize (gradient (fun z => u (z, d)) (Φ y)) =
    normalize (gradient (ℓ (a y)) (Φ y))
  rw [he', gradient_implicit_height (e := e) (hu'.differentiableAt one_ne_zero) hw' hp
    (hw.mono fun _ h => h.2.2), normalize_smul_of_pos (inv_pos.mpr hp)]

end Disk

section Trace

open RemovalCriteria

local notation "R³" => EuclideanSpace ℝ (Fin 3)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The first comparison barrier gives zero trace at tangency. Use a
normal coordinate chart as in hessian_comp_eq_surfaceFrameHessian. -/
theorem contact_trace_zero {Φ : R² → R³} {ℓ : R³ → ℝ} {n : R³}
    {P B : M₂} {C : ℝ} (b : Fin 2 → R²) (e : Fin 2 → R³)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hℓ : ContDiffAt ℝ 2 ℓ (Φ 0))
    (he : ∀ i, fderiv ℝ Φ 0 (b i) = e i)
    (hB : ∀ i j, fderiv ℝ (fderiv ℝ Φ) 0 (b i) (b j) = (-B i j) • n)
    (hbar : |(P * surfaceFrameHessian ℓ (Φ 0) e n B).trace| ≤
      C * (tangentGradientNorm ℓ (Φ 0) n + |ℓ (Φ 0)|))
    (hz : ℓ (Φ 0) = 0) (hn : ‖n‖ = 1) (ht : normalize (gradient ℓ (Φ 0)) = n) :
    (P * Matrix.of fun i j => fderiv ℝ (fderiv ℝ (ℓ ∘ Φ)) 0 (b i) (b j)).trace = 0 := by
  have hgrad := norm_smul_normalize (gradient ℓ (Φ 0))
  rw [ht] at hgrad
  have htg : tangentGradientNorm ℓ (Φ 0) n = 0 := by
    unfold tangentGradientNorm
    nth_rw 1 2 [← hgrad]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self, norm_zero]
  have heq : (Matrix.of fun i j => fderiv ℝ (fderiv ℝ (ℓ ∘ Φ)) 0 (b i) (b j)) =
      surfaceFrameHessian ℓ (Φ 0) e n B := by
    ext i j
    exact hessian_comp_eq_surfaceFrameHessian b hΦ rfl hℓ he hB i j
  rw [heq]
  rw [htg, hz, abs_zero, add_zero, mul_zero] at hbar
  exact abs_nonpos_iff.mp hbar

end Trace

/-- In a hypersurface chart with injective differential, interior
critical points are exactly the two normal tangencies. -/
theorem critical_height_iff_tangency [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    {u : A → ℝ} {Φ : E → A} {x : E} {n : A}
    (hdim : Module.finrank ℝ A = Module.finrank ℝ E + 1)
    (hu : DifferentiableAt ℝ u (Φ x)) (hΦ : DifferentiableAt ℝ Φ x)
    (hi : Function.Injective (fderiv ℝ Φ x)) (hn : ‖n‖ = 1)
    (ht : ∀ w, ⟪n, fderiv ℝ Φ x w⟫ = 0) (hg : gradient u (Φ x) ≠ 0) :
    fderiv ℝ (u ∘ Φ) x = 0 ↔
      normalize (gradient u (Φ x)) = n ∨ normalize (gradient u (Φ x)) = -n := by
  let m := normalize (gradient u (Φ x))
  have hm : ‖m‖ = 1 := norm_normalize hg
  have he (w : E) : fderiv ℝ (u ∘ Φ) x w = ‖gradient u (Φ x)‖ * ⟪m, fderiv ℝ Φ x w⟫ := by
    rw [fderiv_comp _ hu hΦ, ContinuousLinearMap.comp_apply, ← real_inner_smul_left]
    unfold m
    rw [norm_smul_normalize, inner_gradient_left]
  constructor
  · intro h
    let a := ⟪n, m⟫
    have hp : ⟪n, m - a • n⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hn, one_pow, mul_one]
      exact sub_self _
    obtain ⟨w, hw⟩ := tangent_lift hdim hn ht hi hp
    have hmw : ⟪m, fderiv ℝ Φ x w⟫ = 0 := by
      have hh := he w
      rw [h, zero_apply] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (norm_ne_zero_iff.mpr hg)
    have hzero : m = a • n := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [inner_sub_left, ← hw, hmw, real_inner_smul_left, ht, mul_zero, sub_self]
    have ha : |a| = 1 := by
      rw [hzero, norm_smul, hn, Real.norm_eq_abs, mul_one] at hm
      exact hm
    change m = n ∨ m = -n
    rcases eq_or_eq_neg_of_abs_eq ha with h | h
    · left
      rw [hzero, h, one_smul]
    · right
      rw [hzero, h, neg_one_smul]
  · intro h
    ext w
    rw [he, zero_apply]
    change m = n ∨ m = -n at h
    rcases h with h | h
    · rw [h, ht, mul_zero]
    · rw [h, inner_neg_left, ht, neg_zero, mul_zero]

end RemovableSingularityLean.FiniteGenus
