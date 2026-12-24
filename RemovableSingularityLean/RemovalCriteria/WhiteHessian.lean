/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDisk
public import RemovableSingularityLean.RemovalCriteria.WhiteDilationGraph
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Scalar Hessians on the fixed graph in White's argument

§3 and §4. At the horizontal center the matrix of the Hessian is the
negative of the normal derivative matrix. On the rest of the disk
the slope bound controls the conversion to geometric curvature.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set LocalGeometry FiniteGenus
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : Plane}
local notation "G" => (fun x : Plane => i x + u x • n)
local notation "P" => i.toContinuousLinearMap.adjoint
private theorem white_sharp_entry (H : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (he : let b := EuclideanSpace.basisFun (Fin 2) ℝ
      (∑ k, ∑ l, (H (b k) (b l)) ^ 2) = 1) :
    ∃ v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ 2 / 3 ≤ |H v w| := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 ≤ ∑ l, (H (b k) (b l)) ^ 2 := by
    by_contra! h
    change (∑ k, ∑ l, (H (b k) (b l)) ^ 2) = 1 at he
    rw [Fin.sum_univ_two] at he
    linarith only [he, h 0, h 1]
  let z := (InnerProductSpace.toDual ℝ Plane).symm (H (b k))
  have hz (w : Plane) : ⟪z, w⟫ = H (b k) w := InnerProductSpace.toDual_symm_apply
  have hsq : 1 / 2 ≤ ‖z‖ ^ 2 := by
    rw [← b.sum_sq_inner_left]
    simpa only [hz] using hk
  have hnorm : 2 / 3 ≤ ‖z‖ :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by linarith only [hsq])
  have hpos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hnorm
  refine ⟨b k, ‖z‖⁻¹ • z, b.orthonormal.1 k, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · rw [← hz, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul, abs_norm]
    exact hnorm

local notation "H" => (fderiv ℝ (fderiv ℝ u))

private theorem white_first (j : Plane →ₗᵢ[ℝ] E3) (m : E3)
    (hu : ContDiffAt ℝ 2 u a) (v : Plane) :
    fderiv ℝ (fun x => j x + u x • m) a v = j v + (fderiv ℝ u a v) • m := by
  exact DFunLike.congr_fun (j.toContinuousLinearMap.hasFDerivAt.add
    ((hu.differentiableAt (by norm_num)).hasFDerivAt.smul_const m)).fderiv v

private theorem white_second (j : Plane →ₗᵢ[ℝ] E3) (m : E3)
    (hu : ContDiffAt ℝ 2 u a) (v w : Plane) :
    fderiv ℝ (fderiv ℝ (fun x => j x + u x • m)) a v w = H a v w • m := by
  let F := fun x => j x + u x • m
  have hc : ContDiffAt ℝ 2 F a := j.toContinuousLinearMap.contDiff.contDiffAt.add
    (hu.smul contDiffAt_const)
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu' := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hl := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w a)
  have hr := ((hu'.hasFDerivAt.clm_apply (hasFDerivAt_const w a)).smul_const m).const_add (j w)
  have he : (fun b => fderiv ℝ F b w) =ᶠ[𝓝 a] fun b => j w + fderiv ℝ u b w • m :=
    (hu.eventually (by norm_num)).mono fun _ hb => white_first j m hb w
  have h := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) v
  simpa only [ContinuousLinearMap.comp_apply, add_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply] using h

/-- Two unit directions detect a second derivative of size at least
2/3 when the geometric curvature at the center is one. -/
theorem white_hessian_center_strong (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u 0) (h0 : u 0 = 0) (hd : fderiv ℝ u 0 = 0)
    (hg : ∀ᶠ x in 𝓝 0, G x ∈ S ∧ P (G x) = x)
    (hinv : ∀ᶠ y in 𝓝 (0 : E3), y ∈ S → G (P y) = y)
    (hk : gapBaseCurvature S 0 = 1) :
    ∃ v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ 2 / 3 ≤ |H 0 v w| := by
  have hchart : normal_chart S 0 n G := by
    refine ⟨hn, by simp [h0], i.toContinuousLinearMap.contDiff.contDiffAt.add
      (hu.smul contDiffAt_const), hg.mono fun _ h => h.1, ⟨P, ?_, ?_⟩,
      ⟨i, ?_, hi⟩, fun v w => ⟨_, white_second i n hu v w⟩⟩
    · exact hg.mono fun x h => by rw [sub_zero]; exact h.2
    · simpa only [sub_zero] using hinv
    · intro v
      rw [white_first i n hu, hd]
      simp
  obtain ⟨ν, hν, hc, hunit, ht⟩ := hchart.oriented_normal hs
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hν' := hc.differentiableAt one_ne_zero
  have he := hchart.gapBaseCurvature_sq hs hunit.self_of_nhds hν' ht b
  rw [hk] at he
  apply white_sharp_entry
  refine Eq.trans ?_ (show (∑ k, ∑ l, normalMatrix G ν b k l ^ 2) = 1 by simpa using he.symm)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hh := hchart.shape_identity hν hν' ht (b k) (b l)
  rw [white_second i n hu] at hh
  have hh' : H 0 (b k) (b l) = -normalMatrix G ν b k l :=
    smul_left_injective ℝ (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) hh
  exact congrArg (· ^ 2) hh' |>.trans (neg_sq _)

/-- Two unit directions detect a second derivative of size at
least one half when the geometric curvature at the center is one. -/
theorem white_hessian_center (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u 0) (h0 : u 0 = 0) (hd : fderiv ℝ u 0 = 0)
    (hg : ∀ᶠ x in 𝓝 0, G x ∈ S ∧ P (G x) = x)
    (hinv : ∀ᶠ y in 𝓝 (0 : E3), y ∈ S → G (P y) = y)
    (hk : gapBaseCurvature S 0 = 1) :
    ∃ v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ 1 / 2 ≤ |H 0 v w| := by
  obtain ⟨v,w,hv,hw,h⟩ := white_hessian_center_strong hs hn hi hu h0 hd hg hinv hk
  exact ⟨v,w,hv,hw,by linarith⟩

private theorem white_angle {m : E3} {L : ℝ} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a) (hd : ‖fderiv ℝ u a‖ ≤ L)
    (ht : ∀ w, ⟪m, fderiv ℝ G a w⟫ = 0) : 1 ≤ (1 + L) * |⟪m, n⟫| := by
  have hh := ht (P m)
  rw [white_first i n hu, white_projection_split hn hi, inner_add_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hm, one_pow] at hh
  have he : 1 = (⟪n, m⟫ - fderiv ℝ u a (P m)) * ⟪m, n⟫ := by linarith only [hh]
  have hp := (white_projection_lipschitz i).dist_le_mul m 0
  rw [map_zero, dist_zero_right, dist_zero_right, hm] at hp
  have hq : ‖P m‖ ≤ 1 := by simpa using hp
  have hdu := (fderiv ℝ u a).le_of_opNorm_le hd (P m)
  rw [Real.norm_eq_abs] at hdu
  have hinner := abs_real_inner_le_norm n m
  rw [hn, hm] at hinner
  have hdiff : |⟪n, m⟫ - fderiv ℝ u a (P m)| ≤ 1 + L :=
    (abs_sub _ _).trans (by linarith only [hdu, hinner,
      mul_le_of_le_one_right ((norm_nonneg _).trans hd) hq])
  have ha := congrArg abs he
  rw [abs_one, abs_mul] at ha
  exact ha.le.trans (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))

/-- The uniform slope bound converts any unit directional Hessian
entry to a lower bound for curvature everywhere in the graph. -/
theorem white_hessian_le_with_slope {L : ℝ} (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a) (hd : ‖fderiv ℝ u a‖ ≤ L)
    (hg : ∀ᶠ x in 𝓝 a, G x ∈ S)
    {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |H a v w| ≤ (1 + L) ^ 3 * gapBaseCurvature S (G a) := by
  have hx := hg.self_of_nhds
  have hl := add_nonneg zero_le_one ((norm_nonneg _).trans hd)
  obtain ⟨f, hf⟩ := hs _ hx
  let N := gapLocalNormal f ∘ G
  have hG : ContDiffAt ℝ 2 G a := i.toContinuousLinearMap.contDiff.contDiffAt.add
    (hu.smul contDiffAt_const)
  have he := gap_local_normal_eventually hf
  have hD := hG.differentiableAt (by norm_num)
  have hdN := he.self_of_nhds.1.differentiableAt one_ne_zero
  have hzero : f ∘ G =ᶠ[𝓝 a] fun _ => 0 :=
    (hg.and (hG.continuousAt.eventually hf.2.2)).mono fun _ h => h.2.mp h.1
  have ht : ∀ᶠ y in 𝓝 a, ∀ b : Plane,
      fderiv ℝ f (G y) (fderiv ℝ G y b) = 0 ∧ ⟪N y, fderiv ℝ G y b⟫ = 0 := by
    filter_upwards [hG.eventually (by norm_num), hG.continuousAt.eventually he,
      hzero.fderiv (𝕜 := ℝ)] with y hy hy' hz b
    rw [fderiv_comp (f := G) y (hy'.2.2.1.1.contDiffAt.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num)), fderiv_const_apply] at hz
    have hh : fderiv ℝ f (G y) (fderiv ℝ G y b) = 0 := DFunLike.congr_fun hz b
    exact ⟨hh, (hy'.2.2.2 _).mp hh⟩
  have hang := white_angle hn he.self_of_nhds.2.1 hi hu hd (fun b => (ht.self_of_nhds b).2)
  have h₂ := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hν : DifferentiableAt ℝ N a := hdN.comp a hD
  have hdot := hν.hasFDerivAt.inner ℝ (h₂.hasFDerivAt.clm_apply (hasFDerivAt_const w a))
  have hz : (fun y => ⟪N y, fderiv ℝ G y w⟫) =ᶠ[𝓝 a] fun _ => 0 :=
    ht.mono fun _ hy => (hy w).2
  have h := DFunLike.congr_fun (hdot.unique
    ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq hz)) v
  change ⟪N a, fderiv ℝ G a 0 + fderiv ℝ (fderiv ℝ G) a v w⟫ +
    ⟪fderiv ℝ N a v, fderiv ℝ G a w⟫ = 0 at h
  rw [map_zero, zero_add, white_second i n hu, real_inner_smul_right] at h
  have hspeed (b : Plane) (hb : ‖b‖ = 1) : ‖fderiv ℝ G a b‖ ≤ 1 + L := by
    rw [white_first i n hu]
    refine (norm_add_le _ _).trans ?_
    rw [i.norm_map, hb, norm_smul, hn, mul_one]
    have hbd := (fderiv ℝ u a).le_of_opNorm_le hd b
    rw [hb] at hbd
    linarith
  have hdv : ‖fderiv ℝ N a v‖ ≤ gapBaseCurvature S (G a) * (1 + L) := by
    rw [show N = gapLocalNormal f ∘ G from rfl, fderiv_comp (f := G) a hdN hD]
    exact (norm_normal_deriv_le_curvature hs hx hf (ht.self_of_nhds v).1).trans
      (mul_le_mul_of_nonneg_left (hspeed _ hv) (gapBaseCurvature_nonneg _ _))
  have hh := (abs_real_inner_le_norm (fderiv ℝ N a v) (fderiv ℝ G a w)).trans
    (mul_le_mul hdv (hspeed _ hw) (norm_nonneg _) (mul_nonneg (gapBaseCurvature_nonneg _ _) hl))
  rw [eq_neg_of_add_eq_zero_right h, abs_neg, abs_mul] at hh
  have hangle : 1 ≤ (1 + L) * |⟪N a, n⟫| := hang
  linarith only [mul_le_mul_of_nonneg_left hangle (abs_nonneg (H a v w)),
    mul_le_mul_of_nonneg_left hh hl]

/-- The uniform slope bound converts any unit directional Hessian
entry to a lower bound for curvature everywhere in the graph. -/
theorem white_hessian_le_curvature (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hu : ContDiffAt ℝ 2 u a) (hd : ‖fderiv ℝ u a‖ ≤ 2)
    (hg : ∀ᶠ x in 𝓝 a, G x ∈ S)
    {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |H a v w| ≤ 27 * gapBaseCurvature S (G a) := by
  have h := white_hessian_le_with_slope hs hn hi hu hd hg hv hw
  norm_num at h
  exact h

end RemovableSingularityLean.RemovalCriteria
