/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.JOJoint
public import RemovableSingularityLean.OneSidedCurvature.NHTraceContraction
public import RemovableSingularityLean.OneSidedCurvature.NHTraceShape
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RemovableSingularityLean.LocalGeometry.JOEstimates
import Mathlib.Tactic.Ring

/-!
# Taylor errors of the two stationary coefficients

§2. First expand the full ambient Hessian on the segment
between the position-normal pairs. Take the horizontal-vertical trace
and the two vertical slots of the same error.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric Filter Topology ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Form" => (E3 × E3) →L[ℝ] (E3 × E3) →L[ℝ] ℝ
variable {F : E3 → E3 → ℝ} {x y n m g : E3} {M t σ : ℝ}
local notation "J" => Function.uncurry F

private theorem nh_joint_taylor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → ℝ} {z z' d : V} {a b : ℝ}
    (hσ : 0 ≤ σ) (hM : 0 ≤ M) (ha : ‖z'-z‖ ≤ a) (hb : ‖z'-z-d‖ ≤ b)
    (hs : ∀ p ∈ segment ℝ z z', ContDiffAt ℝ 3 G p ∧ ‖iteratedFDeriv ℝ 3 G p‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 G p - iteratedFDeriv ℝ 3 G z‖ ≤ σ) :
    ‖D (D G) z' - D (D G) z‖ ≤ M*a ∧
    ‖D (D G) z' - D (D G) z - D (D (D G)) z d‖ ≤ σ*a + M*b := by
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  have hc := convex_segment z z' (𝕜 := ℝ)
  have hl := left_mem_segment ℝ z z'
  have hr := right_mem_segment ℝ z z'
  have hd (p) (hp : p ∈ segment ℝ z z') : DifferentiableAt ℝ (D (D G)) p :=
    (((hs p hp).1.fderiv_right (m := 2) le_rfl).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsize (p) (hp : p ∈ segment ℝ z z') : ‖D (D (D G)) p‖ ≤ M := by
    have hu := (hs p hp).2.1
    rw [← norm_iteratedFDeriv_fderiv (n := 2),← norm_iteratedFDeriv_fderiv (n := 1),
      norm_iteratedFDeriv_one] at hu
    exact hu
  have hosc (p) (hp : p ∈ segment ℝ z z') : ‖D (D (D G)) p - D (D (D G)) z‖ ≤ σ := by
    refine opNorm_le_bound _ hσ ?_
    intro u
    refine opNorm_le_bound _ (mul_nonneg hσ (norm_nonneg u)) ?_
    intro v
    refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hσ (norm_nonneg u)) (norm_nonneg v)) ?_
    intro w
    have h := (iteratedFDeriv ℝ 3 G p - iteratedFDeriv ℝ 3 G z).le_opNorm ![u,v,w]
    change ‖iteratedFDeriv ℝ 3 G p ![u,v,w] - iteratedFDeriv ℝ 3 G z ![u,v,w]‖ ≤ _ at h
    rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_two_apply,
      iteratedFDeriv_succ_apply_right,iteratedFDeriv_two_apply,Fin.prod_univ_three] at h
    change ‖D (D (D G)) p u v w - D (D (D G)) z u v w‖ ≤
      ‖iteratedFDeriv ℝ 3 G p - iteratedFDeriv ℝ 3 G z‖ * (‖u‖ * ‖v‖ * ‖w‖) at h
    rw [← mul_assoc,← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hs p hp).2.2 (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
  have h₀ := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hd hsize hl hr
  have h₁ := hc.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) hd hosc hl hr
  refine ⟨h₀.trans (mul_le_mul_of_nonneg_left ha hM),?_⟩
  have h₂ := (D (D (D G)) z).le_of_opNorm_le (hsize z hl) (z'-z-d)
  have h := (norm_add_le ..).trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left ha hσ))
    (h₂.trans (mul_le_mul_of_nonneg_left hb hM)))
  rw [map_sub _ (z'-z),← add_sub_assoc,sub_add_cancel] at h
  exact h

private theorem nh_trace_horizontal {R : Form} (h : ‖R‖ ≤ M) :
    |∑ i, R (b₃ i,0) (0,b₃ i)| ≤ 3*M := by
  have hu (i) : |R (b₃ i,0) (0,b₃ i)| ≤ M := by
    have hc := (R (b₃ i,0)).le_of_opNorm_le (R.le_of_opNorm_le h (b₃ i,0)) (0,b₃ i)
    simpa only [Real.norm_eq_abs,Prod.norm_mk,norm_zero,(b₃).orthonormal.1,
      max_eq_left zero_le_one,max_eq_right zero_le_one,mul_one] using hc
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i).trans (le_of_eq (by simp))

private theorem nh_trace_vertical {R : Form} (h : ‖R‖ ≤ M) (v w : E3) :
    |R (0,v) (0,w)| ≤ M*‖v‖*‖w‖ := by
  have hc := (R (0,v)).le_of_opNorm_le (R.le_of_opNorm_le h (0,v)) (0,w)
  simpa only [Real.norm_eq_abs,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] using hc

/-- Linearize in the displacement (t n, -g). The modulus controls
the full third derivative along the short segment. -/
theorem nh_trace_taylor (hM : 1 ≤ M) (hσ : 0 ≤ σ) (hn : ‖n‖ = 1)
    (hy : y = x + t • n) (hm : ‖m-n‖ ≤ 16*M*|t|)
    (hmg : ‖m-n+g‖ ≤ 192*M^2*|t|^2)
    (hs : ∀ p ∈ segment ℝ (x,n) (y,m), ContDiffAt ℝ 3 J p ∧ ‖iteratedFDeriv ℝ 3 J p‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 J p - iteratedFDeriv ℝ 3 J (x,n)‖ ≤ σ) :
    let z := (x,n)
    let z' := (y,m)
    let d := (t • n,-g)
    let R := σ*(16*M*|t|) + M*(192*M^2*|t|^2)
    |joH F z' - joH F z - D (joH F) z d| ≤ 3*R ∧
    (∀ v w, |(joP F z' - joP F z - D (joP F) z d) v w| ≤ R*‖v‖*‖w‖) ∧
    ∀ v w, |(joP F z' - joP F z) v w| ≤ M*(16*M*|t|)*‖v‖*‖w‖ := by
  intro z z' d R
  have h0 := zero_le_one.trans hM
  have ha : ‖z'-z‖ ≤ 16*M*|t| := by
    change ‖(y-x,m-n)‖ ≤ _
    rw [Prod.norm_mk,hy,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs]
    exact max_le (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hM])) hm
  have hb : ‖z'-z-d‖ ≤ 192*M^2*|t|^2 := by
    change ‖(y-x-t • n,m-n- -g)‖ ≤ _
    rw [hy,add_sub_cancel_left,sub_self,sub_neg_eq_add,Prod.norm_mk,norm_zero,
      max_eq_right (norm_nonneg _)]
    exact hmg
  obtain ⟨h₀,h₁⟩ := nh_joint_taylor (G := J) hσ h0 ha hb hs
  have hg := (hs _ (left_mem_segment ℝ _ _)).1
  have hg' := (hs _ (right_mem_segment ℝ _ _)).1
  have hp (v w) : joP F (x,n) v w = D (D J) (x,n) (0,v) (0,w) := chart_vertical_hessian (hg.of_le (by decide)) v w
  have hp' (v w) : joP F (y,m) v w = D (D J) (y,m) (0,v) (0,w) := chart_vertical_hessian (hg'.of_le (by decide)) v w
  unfold z z'
  refine ⟨?_,?_,?_⟩
  · rw [joH_joint (hg'.of_le (by decide)),joH_joint (hg.of_le (by decide)),joH_deriv hg,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact nh_trace_horizontal h₁
  · intro v w
    simp only [sub_apply,joP_deriv hg,hp,hp']
    exact nh_trace_vertical h₁ v w
  · intro v w
    simp only [sub_apply,hp,hp']
    exact nh_trace_vertical h₀ v w

end RemovableSingularityLean.OneSidedCurvature

/-!
## Pointwise remainder in the contracted Jacobi equation

§2. Combine the two stationary equations, the geometric
contraction and the common third-derivative error. Neither the full
Hessian of the height nor the derivative of curvature is estimated.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Frame" => Fin 2 → E3
variable {F : E3 → E3 → ℝ} {x y n m g : E3} {e f A B : Frame}
  {C : Fin 2 → Frame} {t M δ σ : ℝ} {T : E3 →L[ℝ] E3}
local notation "J" => Function.uncurry F

/-- The three errors after dividing by the height. The arguments
are its magnitude, the difference of the shape columns and the
oscillation of the ambient third derivative. -/
@[expose] def nhTraceRemainder (M h δ σ : ℝ) : ℝ :=
  (768*M^3+2080*M^4+2048*M^5)*h + 64*M^2*δ + (48*M+32*M^2)*σ

/-- With height bounded by K times its center value, both moduli
can be evaluated at that common scale. -/
theorem nh_trace_remainder_tendsto {d w : ℝ → ℝ}
    (hd : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 0)) (hw : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 0))
    (M K : ℝ) :
    Tendsto (fun s => nhTraceRemainder M (K*s) (d s) (w s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [nhTraceRemainder,mul_zero,add_zero] using
    ((((hs.const_mul K).const_mul (768*M^3+2080*M^4+2048*M^5)).add
      (hd.const_mul (64*M^2))).add (hw.const_mul (48*M+32*M^2)))

private theorem nh_trace_sum {r a b c d : ℝ}
    (hr : |r| ≤ (192*M^3+1440*M^4+2048*M^5)*|t|^2 + 32*M^2*|t| * δ)
    (ha : |a| ≤ 3*(σ*(16*M*|t|) + M*(192*M^2*|t|^2)))
    (hb : |b| ≤ 2*((σ*(16*M*|t|) + M*(192*M^2*|t|^2))*M))
    (hc : |c| ≤ 2*(M*(16*M*|t|)*δ))
    (hd : |d| ≤ M*(16*M*|t|)*(M*(16*M*|t|))) :
    |r+a+b+c+d| ≤ |t| * nhTraceRemainder M |t| δ σ := by
  refine ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hr ha)) hb)) hc))
    hd)).trans ?_
  unfold nhTraceRemainder
  exact le_of_eq (by ring)

private theorem nh_two_terms {b : ℝ} {u : Fin 2 → ℝ} (h : ∀ i, |u i| ≤ b) :
    |∑ i, u i| ≤ 2*b := by
  rw [Fin.sum_univ_two,two_mul]
  exact (abs_add_le ..).trans (add_le_add (h 0) (h 1))

/-- At each point where the differentiated orthogonality and base
stationarity identities hold, the contraction is bounded by an
explicit modulus. The two differentiated identities are supplied by
`nh_lift_orthogonal` and `nh_shape_derivative`. -/
theorem nh_trace_estimate (hM : 1 ≤ M) (hσ : 0 ≤ σ)
    (hh : ∀ᶠ z in 𝓝 x, ∀ (v : E3) (r : ℝ), F z (r • v) = |r| * F z v)
    (hh' : ∀ (v : E3) (r : ℝ), F y (r • v) = |r| * F y v)
    (h₂ : ‖D (D J) (x,n)‖ ≤ M) (h₂' : ‖D (D J) (y,m)‖ ≤ M)
    (hseg : ∀ p ∈ segment ℝ (x,n) (y,m), ContDiffAt ℝ 3 J p ∧ ‖iteratedFDeriv ℝ 3 J p‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 J p - iteratedFDeriv ℝ 3 J (x,n)‖ ≤ σ)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hα : 0 ≤ ⟪n,m⟫)
    (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (ht' : ∀ i, ⟪m,f i⟫ = 0)
    (ha : ∀ i, ⟪n,A i⟫ = 0) (hs : ∀ i j, ⟪A i,e j⟫ = ⟪A j,e i⟫)
    (hA : ∀ i, ‖A i‖ ≤ M) (hT : ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) (hT' : ‖T‖ ≤ M)
    (hTm : T m = 0) (hδ : ∀ i, ‖T (e i) - A i‖ ≤ δ)
    (hx : joCurvature F (x,n) e A = 0)
    (hy : joCurvature F (y,m) f (fun i => T (f i)) = 0)
    (hxy : y = x + t • n) (hg : ⟪n,g⟫ = 0) (hg' : ‖g‖ ≤ M*|t|)
    (hsmall : 16*M*|t| ≤ 1) (horth : ∀ i, ⟪m,nhLiftColumn n g e A t i⟫ = 0)
    (hc : ∀ i j, ⟪n,C i j⟫ = 0) (hcy : ∀ i j k, ⟪C i j,e k⟫ = ⟪C k i,e j⟫)
    (hd : ∀ k, (∑ i, joP F (x,n) (e i) (C k i)) =
      -D (joH F) (x,n) (e k,A k) - ∑ i, D (joP F) (x,n) (e k,A k) (e i) (A i))
    (hlift : ∀ i j, ⟪T (nhLiftColumn n g e A t i),nhLiftColumn n g e A t j⟫ +
      ⟪m,nhSecondColumn n g e A B C t i j⟫ = 0) :
    |joJacobi F (x,n) e A t g B| ≤ |t| * nhTraceRemainder M |t| δ σ := by
  have h0 := zero_le_one.trans hM
  have hg₀ := (hseg _ (left_mem_segment ℝ _ _)).1
  have hg₁ := (hseg _ (right_mem_segment ℝ _ _)).1
  have h₃ := (hseg _ (left_mem_segment ℝ _ _)).2.1
  have hs₀ := (le_mul_of_one_le_left (abs_nonneg t)
    (show 1 ≤ 16*M by linarith only [hM])).trans hsmall
  obtain ⟨hα₁,hm₁,hα₂,hm₂⟩ := nh_normal_error hn hm hα he ht ha hA hg hg' hsmall horth
  have hr := nh_principal_error hg₀ hh.self_of_nhds h₂ h₃ hM hn he ht ha hs hA hT hT'
    hδ hc hcy hd hs₀ hg' hα₁ hm₁ hα₂ hlift
  obtain ⟨hH,hP,hP'⟩ := nh_trace_taylor hM hσ hn hxy hm₁ hm₂ hseg
  have heq := nh_trace_contraction hg₀ hh hg₁ hh' hn hm he hf ht ht' hTm hx hy t g B
  dsimp only at heq
  rw [heq]
  refine nh_trace_sum hr hH (nh_two_terms ?_) (nh_two_terms ?_) ?_
  · intro i
    refine (hP (e i) (A i)).trans ?_
    rw [he.1,mul_one]
    exact mul_le_mul_of_nonneg_left (hA i) (by positivity)
  · intro i
    refine (hP' (e i) (T (e i)-A i)).trans ?_
    rw [he.1,mul_one]
    exact mul_le_mul_of_nonneg_left (hδ i) (by positivity)
  · have hb : ‖n-m‖ ≤ 16*M*|t| := by rwa [norm_sub_rev]
    exact (joP_bound hg₁ h₂' _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hb h0)
      ((T.le_of_opNorm_le hT' _).trans (mul_le_mul_of_nonneg_left hb h0))
      (norm_nonneg _) (by positivity))

/-- Change from the signed height to its positive representative and
replace the height in the error coefficient by the common disk bound. -/
theorem nh_trace_absolute {a K s : ℝ} (hM : 0 ≤ M) (ha : |a| = 1)
    (ht : a*t = |t|) (hK : |t| ≤ K*s)
    (h : |joJacobi F (x,n) e A t g B| ≤ |t| * nhTraceRemainder M |t| δ σ) :
    |joJacobi F (x,n) e A |t| (a • g) (fun i => a • B i)| ≤
      |t| * nhTraceRemainder M (K*s) δ σ := by
  have heq : joJacobi F (x,n) e A |t| (a • g) (fun i => a • B i) =
      a * joJacobi F (x,n) e A t g B := by
    rw [← ht]
    simp only [joJacobi,joDiv,map_smul,smul_eq_mul,← Finset.mul_sum]
    ring
  rw [heq,abs_mul,ha,one_mul]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  unfold nhTraceRemainder
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hK (by positivity)) le_rfl) le_rfl

end RemovableSingularityLean.OneSidedCurvature
