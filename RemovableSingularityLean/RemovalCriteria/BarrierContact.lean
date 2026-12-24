/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.LeafBarrier
public import RemovableSingularityLean.RemovalCriteria.Sliding
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contact with the perturbed comparison leaf

§3. In a normal chart the second derivative test controls the
full elliptic trace, including mixed entries. Normalizing the radius by two
lets the sliding argument cover the whole comparison cylinder.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Set Topology
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

variable {x n : E} {e : Fin 2 → E} {Φ : F → E}
  {D : E → ℝ} {A P Q : Mat₂} {m M ε τ c : ℝ}

private theorem deriv_deriv_nonpos_of_localMax {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (hmax : IsLocalMax f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hmax.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hmax, hmin] with t ht ht'
    exact le_antisymm ht ht'
  rw [heq.deriv.deriv_eq, deriv_const', deriv_const] at h
  exact h.false

/-- At a local maximum every direction gives a nonpositive second derivative. -/
theorem hessian_nonpos_of_localMax {f : F → ℝ} (hc : ContDiffAt ℝ 2 f 0)
    (hmax : IsLocalMax f 0) (v : F) : fderiv ℝ (fderiv ℝ f) 0 v v ≤ 0 := by
  let l := fun t : ℝ => t • v
  have hl (t) : HasDerivAt l v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v
  have hl₀ : l 0 = 0 := zero_smul ℝ v
  have hcl := (hl 0).continuousAt
  have hcf : ContDiffAt ℝ 2 f (l 0) := hl₀.symm ▸ hc
  have hm : IsLocalMax f (l 0) := hl₀.symm ▸ hmax
  have htest := deriv_deriv_nonpos_of_localMax
    (hcf.continuousAt.comp hcl) (hm.comp_continuous hcl)
  have heq : deriv (f ∘ l) =ᶠ[𝓝 0] fun t => (fderiv ℝ f ∘ l) t v := by
    filter_upwards [hcl.eventually (hcf.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := (hcf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₂ := (hd.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const _ v)
  rw [heq.deriv_eq, h₂.deriv, map_zero, add_zero, hl₀] at htest
  exact htest

/-- Contract a nonpositive quadratic form with a positive definite symmetric
matrix. Completing a square retains both mixed entries. -/
theorem trace_nonpos_of_frameQuadratic (hm : 0 < m) (hP : frameElliptic m M P)
    (hs : P 1 0 = P 0 1) (hQ : ∀ a b, frameQuadratic Q a b ≤ 0) :
    (P * Q).trace ≤ 0 := by
  have hp := (hP 1 0).1
  have hq := hQ 0 1
  simp only [frameQuadratic, one_pow, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_one,
    add_zero, zero_add] at hp hq
  have hpos := hm.trans_le hp
  have hdet : 0 ≤ P 0 0 * P 1 1 - P 0 1 ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ hpos
    have hh := (hP (-P 0 1) (P 0 0)).1
    refine (mul_nonneg hm.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hh.trans ?_)
    rw [frameQuadratic, hs]
    exact le_of_eq (by ring)
  apply nonpos_of_mul_nonpos_right _ hpos
  calc
    _ = frameQuadratic Q (P 0 0) (P 0 1) + (P 0 0 * P 1 1 - P 0 1 ^ 2) * Q 1 1 := by
      simp only [frameQuadratic, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hs]
      ring
    _ ≤ 0 := add_nonpos (hQ _ _) (mul_nonpos_of_nonneg_of_nonpos hdet hq)

/-- The elliptic second derivative test in the selected chart directions. -/
theorem trace_hessian_nonpos_of_localMax {f : F → ℝ}
    (hc : ContDiffAt ℝ 2 f 0) (hmax : IsLocalMax f 0)
    (hm : 0 < m) (hP : frameElliptic m M P) (hs : P 1 0 = P 0 1)
    (b : Fin 2 → F) (hQ : ∀ i j, Q i j = fderiv ℝ (fderiv ℝ f) 0 (b i) (b j)) :
    (P * Q).trace ≤ 0 := by
  refine trace_nonpos_of_frameQuadratic hm hP hs fun a d => ?_
  refine le_trans (le_of_eq ?_) (hessian_nonpos_of_localMax hc hmax (a • b 0 + d • b 1))
  simp only [frameQuadratic, hQ, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem hessian_add_mul {f g : F → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (a : ℝ) (v w : F) :
    fderiv ℝ (fderiv ℝ (fun z => f z + a * g z)) 0 v w =
      fderiv ℝ (fderiv ℝ f) 0 v w + a * fderiv ℝ (fderiv ℝ g) 0 v w := by
  have heq : fderiv ℝ (fun z => f z + a * g z) =ᶠ[𝓝 0] fderiv ℝ f + a • fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hz hz'
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.fun_add
      ((hz'.differentiableAt (by norm_num)).hasFDerivAt.const_mul a)).fderiv
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := hf'.hasFDerivAt.add (hg'.hasFDerivAt.const_smul a)
  rw [heq.fderiv_eq, hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- At an interior maximum the sum of the intrinsic traces is nonpositive.
The normal-coordinate identity expresses the actual Hessian of each restriction. -/
theorem trace_perturbation_nonpos_of_contact {R : E → ℝ}
    (b : Fin 2 → F) (hΦ : ContDiffAt ℝ 2 Φ 0) (hpoint : Φ 0 = x)
    (hD : ContDiffAt ℝ 2 D x) (hR : ContDiffAt ℝ 2 R x)
    (hframe : ∀ i, fderiv ℝ Φ 0 (b i) = e i)
    (hA : ∀ i j, fderiv ℝ (fderiv ℝ Φ) 0 (b i) (b j) = (-A i j) • n)
    (hm : 0 < m) (hP : frameElliptic m M P) (hs : P 1 0 = P 0 1)
    (hmax : IsLocalMax (fun y => D (Φ y) + ε * R (Φ y)) 0) :
    (P * surfaceFrameHessian D x e n A).trace +
      ε * (P * surfaceFrameHessian R x e n A).trace ≤ 0 := by
  have hf : ContDiffAt ℝ 2 (D ∘ Φ) 0 := (hpoint.symm ▸ hD).comp 0 hΦ
  have hg : ContDiffAt ℝ 2 (R ∘ Φ) 0 := (hpoint.symm ▸ hR).comp 0 hΦ
  have hc : ContDiffAt ℝ 2 (fun z => (D ∘ Φ) z + ε * (R ∘ Φ) z) 0 :=
    hf.add (contDiffAt_const.mul hg)
  let Q := surfaceFrameHessian D x e n A + ε • surfaceFrameHessian R x e n A
  have heq (i j) : Q i j =
      fderiv ℝ (fderiv ℝ (fun z => (D ∘ Φ) z + ε * (R ∘ Φ) z)) 0 (b i) (b j) := by
    rw [hessian_add_mul hf hg,
      hessian_comp_eq_surfaceFrameHessian b hΦ hpoint hD hframe hA,
      hessian_comp_eq_surfaceFrameHessian b hΦ hpoint hR hframe hA]
    rfl
  have h := trace_hessian_nonpos_of_localMax hc hmax hm hP hs b heq
  unfold Q at h
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at h
  exact h

/-- The comparison cylinder lies in the closed ball of radius two. -/
theorem norm_le_two_of_cylinder {y u : E} {z : ℝ} (hu : ‖u‖ = 1)
    (hy : ‖y‖ ≤ 1) (hz : |z| ≤ 1) : ‖y + z • u‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  linarith only [hy, hz]

/-- For s = r/2 the radial trace is divided by 2^τ. The coefficient of
s^(τ−2) therefore becomes c/4. -/
theorem scaled_radial_lower {r R : ℝ} (hr : 0 ≤ r) (h : c * r ^ (τ - 2) ≤ R) :
    c / 4 * (r / 2) ^ (τ - 2) ≤ R / (2 : ℝ) ^ τ := by
  rw [Real.div_rpow hr (by norm_num), Real.rpow_sub (by norm_num : (0 : ℝ) < 2) τ 2,
    Real.rpow_two, div_div_eq_mul_div]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ τ))
  ring

private theorem scaled_gradient_le {r : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) :
    ε / (2 : ℝ) ^ τ * τ * r ^ (τ - 1) ≤ ε * τ * (r / 2) ^ (τ - 1) := by
  rw [Real.div_rpow hr (by norm_num), Real.rpow_sub (by norm_num : (0 : ℝ) < 2) τ 1,
    Real.rpow_one, div_div_eq_mul_div]
  calc
    _ ≤ 2 * (ε / (2 : ℝ) ^ τ * τ * r ^ (τ - 1)) :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = _ := by ring

/-- Both differential conclusions needed by the sliding argument on a cylinder
of radius and half-height one. -/
theorem scaled_contact_test (b : Fin 2 → F)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hpoint : Φ 0 = x) (hx : x ≠ 0) (hD : ContDiffAt ℝ 2 D x)
    (he : Orthonormal ℝ e) (hn : ‖n‖ = 1) (ht : ∀ i, ⟪n, e i⟫ = 0)
    (hframe : ∀ i, fderiv ℝ Φ 0 (b i) = e i)
    (hA : ∀ i j, fderiv ℝ (fderiv ℝ Φ) 0 (b i) (b j) = (-A i j) • n)
    (hm : 0 < m) (hP : frameElliptic m M P) (hs : P 1 0 = P 0 1)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hmax : IsLocalMax (fun y => D (Φ y) + ε * (‖Φ y‖ / 2) ^ τ) 0) :
    tangentGradientNorm D x n ≤ ε * τ * (‖x‖ / 2) ^ (τ - 1) ∧
    (P * surfaceFrameHessian D x e n A).trace +
      ε * ((P * surfaceFrameHessian (radialPower τ) x e n A).trace / (2 : ℝ) ^ τ) ≤ 0 := by
  have heq : (fun y => D (Φ y) + ε * (‖Φ y‖ / 2) ^ τ) =
      fun y => D (Φ y) + ε / (2 : ℝ) ^ τ * ‖Φ y‖ ^ τ := by
    funext y
    rw [Real.div_rpow (norm_nonneg _) (by norm_num)]
    ring
  rw [heq] at hmax
  have hg := tangentGradientNorm_le_of_contact (ε := ε / (2 : ℝ) ^ τ) b
    (hΦ.differentiableAt (by norm_num))
    hpoint hx (hD.differentiableAt (by norm_num)) he hn ht hframe (by positivity) hτ hmax
  refine ⟨hg.trans (scaled_gradient_le (norm_nonneg _) hε hτ), ?_⟩
  have hh := trace_perturbation_nonpos_of_contact (ε := ε / (2 : ℝ) ^ τ)
    b hΦ hpoint hD (contDiffAt_radialPower hx τ) hframe hA hm hP hs hmax
  exact le_trans (le_of_eq (by ring)) hh

section Slide

variable {X : Type*} [TopologicalSpace X] {pos : X → E} {V : Set X} {p : X}
  {W : ℝ → E → ℝ} {S T a L : ℝ} {u : X → ℝ}

/-- The initial defining function is bounded below by −2L times the rescaled
radius. A strictly negative parameter derivative gives the starting comparison.
No uniform separation at the terminal leaf is required as input. -/
private theorem slide_from_derivative_tests {η : ℝ} {g J : ℝ → X → ℝ} {R : X → ℝ}
    (hS : 0 ≤ S) (hT : 0 < T) (hτ : 0 < τ) (hτ' : τ < 1)
    (hη : 0 ≤ η) (hsmall : 2 * η < c / 4)
    (hr : ∀ z ∈ closure V, ‖pos z‖ ≤ 2) (hx : ∀ z ∈ V, pos z ≠ 0)
    (hbar : ∀ s ∈ Ioo 0 T, ∀ z ∈ V, |J s z| ≤ η * (g s z + |W s (pos z)|))
    (hrad : ∀ z ∈ V, c / 4 * (‖pos z‖ / 2) ^ (τ - 2) ≤ R z)
    (htest : ∀ ε : ℝ, 0 < ε → ∀ s ∈ Ioo 0 T, ∀ z ∈ V,
      IsLocalMax (fun y => W s (pos y) + ε * (‖pos y‖ / 2) ^ τ) z →
      g s z ≤ ε * τ * (‖pos z‖ / 2) ^ (τ - 1) ∧ J s z + ε * R z ≤ 0)
    (ho : IsOpen V) (hk : IsCompact (closure V)) (hp : p ∈ closure V)
    (hpos : Continuous pos) (hp₀ : pos p = 0) (ha : 0 < a)
    (hW : ContinuousOn (fun q : ℝ × X => W q.1 (pos q.2)) (Icc (-S) T ×ˢ closure V))
    (h₀ : W 0 0 = 0)
    (hlin : ∀ z ∈ V, ∀ y ∈ segment ℝ (0 : E) (pos z),
      DifferentiableAt ℝ (W 0) y ∧ ‖fderiv ℝ (W 0) y‖ ≤ L)
    (hmove : ∀ z ∈ closure V, ∀ t ∈ Ioo (-S) T, deriv (fun s => W s (pos z)) t ≤ -a)
    (hlevel : ∀ z ∈ frontier V, z ≠ p → 0 < u z → u z ≤ S ∧ W (-u z) (pos z) = 0)
    (hend : ∀ z ∈ closure V, W T (pos z) < 0) :
    ∀ δ : ℝ, 0 < δ → ∃ z ∈ frontier V, z ≠ p ∧ u z < δ := by
  have hdrop (z) (hz : z ∈ closure V) (s) (hs : s ∈ Icc (-S) T)
      (t) (ht : t ∈ Icc (-S) T) (hst : s ≤ t) :
      W t (pos z) - W s (pos z) ≤ -a * (t - s) := by
    have hc : ContinuousOn (fun r => W r (pos z)) (Icc (-S) T) :=
      hW.comp (continuous_id.prodMk (continuous_const (y := z))).continuousOn
        (fun _ hr => ⟨hr, hz⟩)
    have hm := hmove z hz
    rw [← interior_Icc] at hm
    have hd : DifferentiableOn ℝ (fun r => W r (pos z)) (interior (Icc (-S) T)) := by
      intro r hr
      exact (differentiableAt_of_deriv_ne_zero
        ((hm r hr).trans_lt (neg_neg_of_pos ha)).ne).differentiableWithinAt
    exact (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hc hd hm s hs t ht hst
  have hz' : (0 : ℝ) ∈ Icc (-S) T := ⟨neg_nonpos.mpr hS, hT.le⟩
  have hsub : Icc (0 : ℝ) T ⊆ Icc (-S) T := Icc_subset_Icc_left hz'.1
  have hlast : ContinuousOn (fun z => W T (pos z)) (closure V) :=
    hW.comp ((continuous_const (y := T)).prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hsub ⟨hT.le, le_rfl⟩, hz⟩)
  obtain ⟨z₀, hz₀, hzmax⟩ := hk.exists_isMaxOn ⟨p, hp⟩ hlast
  refine sliding_boundary_value (D := fun q => W q.1 (pos q.2)) (r := fun z => ‖pos z‖ / 2)
    (A := 2 * L) ho hk hp (hpos.norm.div_const 2) (by rw [hp₀, norm_zero, zero_div])
    (fun z hz => ⟨by positivity, (div_le_one two_pos).mpr (hr z hz)⟩)
    (fun z hz => half_pos (norm_pos_iff.mpr (hx z hz))) hT hτ hτ' ha
    (neg_pos.mpr (hend z₀ hz₀)) hη hsmall
    (hW.mono (prod_mono hsub Subset.rfl)) ?_ ?_ ?_ ?_ ?_ hbar hrad htest
  · intro z hz
    have h := leaf_linear_lower (convex_segment (0 : E) (pos z))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) h₀
      (fun _ hy => (hlin z hz _ hy).1) (fun _ hy => (hlin z hz _ hy).2)
    rw [show 2 * L * (‖pos z‖ / 2) = L * ‖pos z‖ by ring]
    exact h
  · intro z hz s hs
    have h := hdrop z hz 0 hz' s (hsub hs) hs.1
    rw [sub_zero] at h
    exact sub_nonpos.mp (h.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hs.1))
  · intro z hz hne hu
    obtain ⟨ht, he⟩ := hlevel z hz hne hu
    have h := hdrop z hz.1 (-u z) ⟨neg_le_neg ht, (neg_nonpos.mpr hu.le).trans hT.le⟩
      0 hz' (neg_nonpos.mpr hu.le)
    rw [he, sub_zero, zero_sub, neg_neg, neg_mul] at h
    exact h
  · intro z hz
    rw [neg_neg]
    exact hzmax hz
  · intro s hs
    have h := hdrop p hp 0 hz' s (hsub ⟨hs.1.le, hs.2⟩) hs.1.le
    rw [hp₀, h₀, sub_zero, sub_zero, neg_mul] at h
    rw [hp₀]
    exact h.trans_lt (neg_neg_of_pos (mul_pos ha hs.1))

end Slide

universe uX

/-- §3 in normal charts. Select the exponent, leaf tolerance and
scale before the surface or the comparison family. The hypotheses on the
coefficients concern the original integrand. The stationarity equations use
the dilated integrand. The first conclusion rules out zero contact without
any boundary assumptions. The second applies the slide to a compact closure.

The parameter is translated to start at zero. For the lower comparison take
W(s,x) = −ℓ_{−s}(x). For the upper comparison take W(s,x) = ℓ_s(x) and use
the opposite signed height u. In either case W(−u(z),pos(z)) = 0. -/
theorem stationary_contact_and_sliding {B L : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ τ d h₀ : ℝ, 0 < τ ∧ τ < 1 ∧ 1 - τ < m / M ∧ 0 < d ∧ 0 < h₀ ∧
    ∀ {X : Type uX} [TopologicalSpace X] {pos : X → E} {V : Set X}
      {G : E → E → ℝ} {ν : X → E} {e : X → Fin 2 → E} {A : X → Mat₂}
      {w : E} {W : ℝ → E → ℝ} {h T : ℝ},
      0 ≤ h → h ≤ h₀ → 0 < T → ‖w‖ = 1 →
      (∀ z ∈ closure V, ‖pos z‖ ≤ 2) → (∀ z ∈ V, pos z ≠ 0) →
      (∀ z ∈ V, ∃ (φ : F → X) (b : Fin 2 → F),
        φ 0 = z ∧ ContinuousAt φ 0 ∧ ContDiffAt ℝ 2 (pos ∘ φ) 0 ∧
        (∀ i, fderiv ℝ (pos ∘ φ) 0 (b i) = e z i) ∧
        ∀ i j, fderiv ℝ (fderiv ℝ (pos ∘ φ)) 0 (b i) (b j) = (-A z i j) • ν z) →
      (∀ z ∈ V,
        let x := pos z
        let n := ν z
        let P := frameHessian (G (h • x)) n (e z)
        Orthonormal ℝ (e z) ∧ ‖n‖ = 1 ∧ (∀ i, ⟪n, e z i⟫ = 0) ∧
        (∀ (v : E) (t : ℝ), G (h • x) (t • v) = |t| * G (h • x) v) ∧
        ContDiffAt ℝ 2 (G (h • x)) n ∧ frameElliptic m M P ∧
        (P * A z).trace = -mixedNormalTrace (fun y => G (h • y)) x n ∧
        |mixedNormalTrace G (h • x) n| ≤ B) →
      (∀ s ∈ Ioo 0 T, ∀ (y : E) (t : ℝ), W s (y + t • w) = W s y + t) →
      (∀ s ∈ Ioo 0 T, ∀ z ∈ V,
        let x := pos z
        let y := leafPoint (W s) w x
        ContDiffAt ℝ 2 (W s) x ∧ ‖fderiv ℝ (W s) x‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (W s)) x‖ ≤ d ∧
        leafCoefficientBounds G (h • x) (h • y) (ν z) B B ∧
        ∀ n : E, n = leafNormal (W s) y ∨ n = -leafNormal (W s) y →
          leafOperator (fun q => G (h • q)) (W s) y n = 0) →
      (∀ ε : ℝ, 0 < ε → ∀ s ∈ Ioo 0 T, ∀ z ∈ V,
        W s (pos z) + ε * (‖pos z‖ / 2) ^ τ = 0 →
          ¬IsLocalMax (fun y => W s (pos y) + ε * (‖pos y‖ / 2) ^ τ) z) ∧
      ∀ {p : X} {S a : ℝ} {u : X → ℝ},
        0 ≤ S → 0 < a → IsOpen V → IsCompact (closure V) → p ∈ closure V →
        Continuous pos → pos p = 0 →
        ContinuousOn (fun q : ℝ × X => W q.1 (pos q.2)) (Icc (-S) T ×ˢ closure V) →
        W 0 0 = 0 →
        (∀ z ∈ V, ∀ y ∈ segment ℝ (0 : E) (pos z),
          DifferentiableAt ℝ (W 0) y ∧ ‖fderiv ℝ (W 0) y‖ ≤ L) →
        (∀ z ∈ closure V, ∀ t ∈ Ioo (-S) T, deriv (fun s => W s (pos z)) t ≤ -a) →
        (∀ z ∈ frontier V, z ≠ p → 0 < u z → u z ≤ S ∧ W (-u z) (pos z) = 0) →
        (∀ z ∈ closure V, W T (pos z) < 0) →
        ∀ δ : ℝ, 0 < δ → ∃ z ∈ frontier V, z ≠ p ∧ u z < δ := by
  obtain ⟨τ, c, hτ, hτ', hgap, hc, hradial⟩ := exists_radial_barrier hm hmM
  obtain ⟨r₀, hr₀, hbound⟩ := hradial 2 B two_pos hB
  obtain ⟨d, hd, hη, hsmall⟩ := exists_leaf_barrier_smallness hB hL
    (show 0 < c / 4 by positivity)
  refine ⟨τ, d, min r₀ (min 1 (d / (B + 1))), hτ, hτ', hgap, hd, by positivity, ?_⟩
  intro X _ pos V G ν e A w W h T hh hs hT hw hr hx hcharts hsurface hvert hleaf
  have hs₀ := hs.trans (min_le_left _ _)
  have hs₁ := hs.trans (min_le_right _ _)
  have hh₁ := hs₁.trans (min_le_left _ _)
  have hhB : h * B ≤ d :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh).trans
      ((le_div_iff₀ (by positivity : 0 < B + 1)).mp (hs₁.trans (min_le_right _ _)))
  let P (z) := frameHessian (G (h • pos z)) (ν z) (e z)
  let g (s z) := tangentGradientNorm (W s) (pos z) (ν z)
  let J (s z) := (P z * surfaceFrameHessian (W s) (pos z) (e z) (ν z) (A z)).trace
  let R (z) := (P z * surfaceFrameHessian (radialPower τ) (pos z) (e z) (ν z) (A z)).trace /
    (2 : ℝ) ^ τ
  have hbar (s) (hst : s ∈ Ioo 0 T) (z) (hz : z ∈ V) :
      |J s z| ≤ 2 * (9 * B + 2 * L) * d * (g s z + |W s (pos z)|) := by
    obtain ⟨he, hn, ht, hhom, hC, _, hstat, _⟩ := hsurface z hz
    obtain ⟨hW, hW₁, hW₂, hcoeff, hvan⟩ := hleaf s hst z hz
    exact leaf_barrier_estimate (G := fun y => G (h • y)) hw (hvert s hst)
      (hW.differentiableAt (by norm_num)) hB hL hd.le hW₁ hW₂ hn he ht hhom hC hstat
      (leafCoefficientBounds_dilate hh hh₁ hB hhB hcoeff) hvan
  have hrad (z) (hz : z ∈ V) : c / 4 * (‖pos z‖ / 2) ^ (τ - 2) ≤ R z := by
    obtain ⟨he, hn, _, _, _, hP, hstat, hH⟩ := hsurface z hz
    refine scaled_radial_lower (norm_nonneg _)
      (hbound hh hs₀ (hx z hz) (hr z (subset_closure hz)) he hn hP hstat ?_)
    rw [mixedNormalTrace_dilate, abs_mul, abs_of_nonneg hh, mul_comm B h]
    exact mul_le_mul_of_nonneg_left hH hh
  have htest (ε) (hε : 0 < ε) (s) (hst : s ∈ Ioo 0 T) (z) (hz : z ∈ V)
      (hmax : IsLocalMax (fun y => W s (pos y) + ε * (‖pos y‖ / 2) ^ τ) z) :
      g s z ≤ ε * τ * (‖pos z‖ / 2) ^ (τ - 1) ∧ J s z + ε * R z ≤ 0 := by
    obtain ⟨φ, b, hφ₀, hφ, hΦ, hframe, hA⟩ := hcharts z hz
    obtain ⟨he, hn, ht, _, hC, hP, _, _⟩ := hsurface z hz
    have hsym : P z 1 0 = P z 0 1 :=
      hC.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (e z 1) (e z 0)
    have hmax' : IsLocalMax (fun y => W s (pos y) + ε * (‖pos y‖ / 2) ^ τ) (φ 0) := by
      rwa [hφ₀]
    exact scaled_contact_test b hΦ (congrArg pos hφ₀) (hx z hz) (hleaf s hst z hz).1
      he hn ht hframe hA hm hP hsym hε.le hτ.le (hmax'.comp_continuous hφ)
  constructor
  · intro ε hε s hst z hz hzero hmax
    obtain ⟨hg, hnonpos⟩ := htest ε hε s hst z hz hmax
    exact hnonpos.not_gt (positive_trace_at_contact hε (half_pos (norm_pos_iff.mpr (hx z hz)))
      ((div_le_one two_pos).mpr (hr z (subset_closure hz))) hτ' hη hsmall hzero hg
      (hbar s hst z hz) (hrad z hz))
  · intro p S a u hS ha ho hk hp hpos hp₀ hW h₀ hlin hmove hlevel hend
    exact slide_from_derivative_tests hS hT hτ hτ' hη hsmall hr hx hbar hrad htest
      ho hk hp hpos hp₀ ha hW h₀ hlin hmove hlevel hend

private theorem leafPoint_neg (D : E → ℝ) (w y : E) :
    leafPoint (-D) (-w) y = leafPoint D w y := by
  simp only [leafPoint, Pi.neg_apply, neg_neg, smul_neg, neg_smul]

private theorem leafNormal_neg (D : E → ℝ) (y : E) :
    leafNormal (-D) y = -leafNormal D y := by
  unfold leafNormal gradient
  rw [fderiv_neg, map_neg, norm_neg, smul_neg]

private theorem leaf_fderiv_neg (D : E → ℝ) : fderiv ℝ (-D) = -fderiv ℝ D := by
  funext y
  exact fderiv_neg

private theorem leafOperator_neg (G : E → E → ℝ) (D : E → ℝ) (y n : E) :
    leafOperator G (-D) y n = -leafOperator G D y n := by
  simp only [leafOperator, leaf_fderiv_neg, fderiv_neg, ambientPair, neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_add]

private theorem signed_boundary_extrema {X : Type*} [TopologicalSpace X]
    {V : Set X} {p : X} {u : X → ℝ} {S T : ℝ}
    (hb : ∀ z ∈ frontier V, z ≠ p → u z - u p ∈ Icc (-S) T)
    (hl : ∀ δ : ℝ, 0 < δ → ∃ z ∈ frontier V, z ≠ p ∧ u z - u p < δ)
    (hu : ∀ δ : ℝ, 0 < δ → ∃ z ∈ frontier V, z ≠ p ∧ -(u z - u p) < δ) :
    sInf (u '' (frontier V \ {p})) ≤ u p ∧ u p ≤ sSup (u '' (frontier V \ {p})) := by
  let U := u '' (frontier V \ {p})
  have hL : BddBelow U := by
    refine ⟨u p - S, ?_⟩
    rintro _ ⟨z, ⟨hz, hne⟩, rfl⟩
    linarith only [(hb z hz hne).1]
  have hU : BddAbove U := by
    refine ⟨u p + T, ?_⟩
    rintro _ ⟨z, ⟨hz, hne⟩, rfl⟩
    linarith only [(hb z hz hne).2]
  change sInf U ≤ u p ∧ u p ≤ sSup U
  constructor
  · by_contra! h
    obtain ⟨z, hz, hne, hlt⟩ := hl _ (sub_pos.mpr h)
    have hle : sInf U ≤ u z := csInf_le hL ⟨z, ⟨hz, hne⟩, rfl⟩
    linarith only [hle, hlt]
  · by_contra! h
    obtain ⟨z, hz, hne, hlt⟩ := hu _ (sub_pos.mpr h)
    have hle : u z ≤ sSup U := le_csSup hU ⟨z, ⟨hz, hne⟩, rfl⟩
    linarith only [hle, hlt]

/-- The two inequalities of §3 for one comparison family. Write W(s,x)
for the defining function at parameter u(p) + s. The two directions use the
same scale and graph tolerance, with opposite vertical axes. -/
theorem stationary_sliding_extrema {B L : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ d h₀ : ℝ, 0 < d ∧ 0 < h₀ ∧
    ∀ {X : Type uX} [TopologicalSpace X] {pos : X → E} {V : Set X}
      {G : E → E → ℝ} {ν : X → E} {e : X → Fin 2 → E} {A : X → Mat₂}
      {w : E} {W : ℝ → E → ℝ} {h S T a : ℝ} {p : X} {u : X → ℝ},
      0 ≤ h → h ≤ h₀ → 0 < S → 0 < T → 0 < a → ‖w‖ = 1 →
      (∀ z ∈ closure V, ‖pos z‖ ≤ 2) → (∀ z ∈ V, pos z ≠ 0) →
      (∀ z ∈ V, ∃ (φ : F → X) (b : Fin 2 → F),
        φ 0 = z ∧ ContinuousAt φ 0 ∧ ContDiffAt ℝ 2 (pos ∘ φ) 0 ∧
        (∀ i, fderiv ℝ (pos ∘ φ) 0 (b i) = e z i) ∧
        ∀ i j, fderiv ℝ (fderiv ℝ (pos ∘ φ)) 0 (b i) (b j) = (-A z i j) • ν z) →
      (∀ z ∈ V,
        let x := pos z
        let n := ν z
        let P := frameHessian (G (h • x)) n (e z)
        Orthonormal ℝ (e z) ∧ ‖n‖ = 1 ∧ (∀ i, ⟪n, e z i⟫ = 0) ∧
        (∀ (v : E) (t : ℝ), G (h • x) (t • v) = |t| * G (h • x) v) ∧
        ContDiffAt ℝ 2 (G (h • x)) n ∧ frameElliptic m M P ∧
        (P * A z).trace = -mixedNormalTrace (fun y => G (h • y)) x n ∧
        |mixedNormalTrace G (h • x) n| ≤ B) →
      (∀ s ∈ Ioo (-S) T, ∀ (y : E) (t : ℝ), W s (y + t • w) = W s y + t) →
      (∀ s ∈ Ioo (-S) T, ∀ z ∈ V,
        let x := pos z
        let y := leafPoint (W s) w x
        ContDiffAt ℝ 2 (W s) x ∧ ‖fderiv ℝ (W s) x‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (W s)) x‖ ≤ d ∧
        leafCoefficientBounds G (h • x) (h • y) (ν z) B B ∧
        ∀ n : E, n = leafNormal (W s) y ∨ n = -leafNormal (W s) y →
          leafOperator (fun q => G (h • q)) (W s) y n = 0) →
      IsOpen V → IsCompact (closure V) → p ∈ closure V → Continuous pos → pos p = 0 →
      ContinuousOn (fun q : ℝ × X => W q.1 (pos q.2)) (Icc (-S) T ×ˢ closure V) →
      W 0 0 = 0 →
      (∀ z ∈ V, ∀ y ∈ segment ℝ (0 : E) (pos z),
        DifferentiableAt ℝ (W 0) y ∧ ‖fderiv ℝ (W 0) y‖ ≤ L) →
      (∀ z ∈ closure V, ∀ t ∈ Ioo (-S) T, deriv (fun s => W s (pos z)) t ≤ -a) →
      (∀ z ∈ frontier V, z ≠ p → u z - u p ∈ Icc (-S) T ∧ W (u z - u p) (pos z) = 0) →
      (∀ z ∈ closure V, W T (pos z) < 0 ∧ 0 < W (-S) (pos z)) →
      sInf (u '' (frontier V \ {p})) ≤ u p ∧ u p ≤ sSup (u '' (frontier V \ {p})) := by
  obtain ⟨_, d, h₀, _, _, _, hd, hh₀, hslide⟩ :=
    stationary_contact_and_sliding.{uX} hm hmM hB hL
  refine ⟨d, h₀, hd, hh₀, ?_⟩
  intro X _ pos V G ν e A w W h S T a p u hh hs hS hT ha hw hr hx hcharts hsurface
    hvert hleaf ho hk hp hpos hp₀ hW h₀ hlin hmove hlevel hend
  have hfwd {s : ℝ} (hs : s ∈ Ioo 0 T) : s ∈ Ioo (-S) T :=
    ⟨(neg_neg_of_pos hS).trans hs.1, hs.2⟩
  have hrev {s : ℝ} (hs : s ∈ Ioo 0 S) : -s ∈ Ioo (-S) T :=
    ⟨neg_lt_neg hs.2, (neg_neg_of_pos hs.1).trans hT⟩
  refine signed_boundary_extrema (fun z hz hne => (hlevel z hz hne).1) ?_ ?_
  · let U := fun s => -W (-s)
    have hbase := hslide (W := U) (w := -w) hh hs hS (by rw [norm_neg, hw]) hr hx
      hcharts hsurface (fun _ ht => neg_leaf_translate (hvert _ (hrev ht)))
    have hback : ∀ t ∈ Ioo 0 S, ∀ z ∈ V,
        let x := pos z
        let y := leafPoint (U t) (-w) x
        ContDiffAt ℝ 2 (U t) x ∧ ‖fderiv ℝ (U t) x‖ ≤ L ∧
        ‖fderiv ℝ (fderiv ℝ (U t)) x‖ ≤ d ∧
        leafCoefficientBounds G (h • x) (h • y) (ν z) B B ∧
        ∀ n : E, n = leafNormal (U t) y ∨ n = -leafNormal (U t) y →
          leafOperator (fun q => G (h • q)) (U t) y n = 0 := by
      intro t ht z hz x y
      obtain ⟨hc, h₁, h₂, hcoeff, hvan⟩ := hleaf _ (hrev ht) z hz
      have hy : y = leafPoint (W (-t)) w x := leafPoint_neg _ _ _
      rw [hy]
      unfold U
      rw [leaf_fderiv_neg, Pi.neg_apply, fderiv_neg, ContinuousLinearMap.opNorm_neg,
        ContinuousLinearMap.opNorm_neg]
      refine ⟨hc.neg, h₁, h₂, hcoeff, ?_⟩
      intro n hn
      rw [leafNormal_neg, neg_neg] at hn
      rw [leafOperator_neg, hvan n hn.symm, neg_zero]
    refine (hbase hback).2 (u := fun z => u z - u p) hT.le ha ho hk hp hpos hp₀
      ?_ ?_ ?_ ?_ ?_ ?_
    · have hcont : Continuous (fun q : ℝ × X => (-q.1, q.2)) :=
        continuous_fst.neg.prodMk continuous_snd
      have hmap : MapsTo (fun q : ℝ × X => (-q.1, q.2))
          (Icc (-T) S ×ˢ closure V) (Icc (-S) T ×ˢ closure V) :=
        fun q hq => ⟨⟨neg_le_neg hq.1.2, neg_le.mp hq.1.1⟩, hq.2⟩
      exact (hW.comp hcont.continuousOn hmap).neg
    · simp only [U, neg_zero, Pi.neg_apply, h₀]
    · intro z hz y hy
      obtain ⟨hy₁, hy₂⟩ := hlin z hz y hy
      simp only [U, neg_zero, fderiv_neg, ContinuousLinearMap.opNorm_neg]
      exact ⟨hy₁.neg, hy₂⟩
    · intro z hz t ht
      change deriv (fun s => -W (-s) (pos z)) t ≤ -a
      rw [deriv.fun_neg, deriv_comp_neg (fun s => W s (pos z)), neg_neg]
      exact hmove z hz _ ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩
    · intro z hz hne _
      obtain ⟨hu, heq⟩ := hlevel z hz hne
      exact ⟨hu.2, by simp only [U, neg_neg, Pi.neg_apply, heq, neg_zero]⟩
    · exact fun z hz => neg_neg_of_pos (hend z hz).2
  · have hbase := hslide (W := W) hh hs hT hw hr hx hcharts hsurface
      (fun _ ht => hvert _ (hfwd ht)) (fun _ ht => hleaf _ (hfwd ht))
    refine hbase.2 (u := fun z => -(u z - u p)) hS.le ha ho hk hp hpos hp₀
      hW h₀ hlin hmove ?_ (fun z hz => (hend z hz).1)
    intro z hz hne _
    obtain ⟨hu, heq⟩ := hlevel z hz hne
    exact ⟨neg_le.mp hu.1, by rw [neg_neg]; exact heq⟩

end RemovableSingularityLean.RemovalCriteria
