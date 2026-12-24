/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVShape
public import RemovableSingularityLean.OneSidedCurvature.HigherFrame
import RemovableSingularityLean.LocalGeometry.SVCoverNormal
import RemovableSingularityLean.LocalGeometry.JOFrame
import RemovableSingularityLean.LocalGeometry.JOEndo
import RemovableSingularityLean.FiniteGenus.DirectionAreaBase
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Shape operator for the stability inequality on a stationary patch

§2. Use centered normal coordinates with the
prescribed orientation. The same matrix gives the stationary trace in
the Jacobi formula and the squared geometric curvature in the estimate.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry FiniteGenus RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1

variable {S W : Set E3} {y n : E3} {N : E3 → E3} {X : Plane → E3}
    {F : E3 → E3 → ℝ} {l : ℝ} {e : Fin 2 → E3} {T : E3 →L[ℝ] E3}
local notation "M₀" => (S ⊓ W)
local notation "a" => svShape M₀ N

/-- Neither the restriction to the open window nor the choice of sign
in the normal changes the tangential gradient. -/
theorem higher_window_gradient (hs : embedded_surface S) (ho : IsOpen W)
    (hy : y ∈ S ∩ W) (hn : euclideanUnitNormal S y n) (u : E3 → ℝ) :
    gapBaseGradient S u y = gapTangentialGradient (S ∩ W) n u y := by
  let g := (hs y hy.1).choose
  have hg : defines_surface_at 2 g S y := (hs y hy.1).choose_spec
  obtain ⟨_, hm, _, hr⟩ := (gap_local_normal_eventually hg).self_of_nhds
  obtain ⟨hn,f,hf,hfo⟩ := hn
  have he : gapLocalNormal g y = n ∨ gapLocalNormal g y = -n := by
    have hg' : defines_surface_at 1 g S y := ⟨hg.1.of_le (by norm_num), hg.2⟩
    apply hf.normal_eq_or_eq_neg hg' hy.1 (ν := n) (η := gapLocalNormal g y)
    · exact norm_tangentSpace_vectorSpace.trans hn
    · exact norm_tangentSpace_vectorSpace.trans hm
    · rw [mfderiv_eq_fderiv]
      exact hfo
    · rw [mfderiv_eq_fderiv]
      exact fun v => (hr v).mp
  rw [gapBaseGradient, gapBaseNormal, dite_eq_left (hs y hy.1)]
  change gapTangentialGradient S (NormedSpace.normalize (gapLocalNormal g y)) u y = _
  rw [NormedSpace.normalize_eq_self_of_norm_eq_one hm]
  have h : gapTangentialGradient (S ∩ W) n u y = gapTangentialGradient S n u y := by
    simp only [gapTangentialGradient, gradientWithin, fderivWithin_inter (ho.mem_nhds hy.2)]
  rw [h]
  rcases he with h' | h'
  · rw [h']
  · rw [h', gapTangentialGradient_neg]

private theorem higher_window_shape (hs : embedded_surface S) (ho : IsOpen W)
    (hN : ContinuousOn N M₀) (hn : ∀ z ∈ M₀, euclideanUnitNormal S z (N z))
    (hy : y ∈ M₀) (h : normal_chart S y (N y) X) :
    DifferentiableAt ℝ (N ∘ X) 0 ∧
    (∀ᶠ u in 𝓝 0, ∀ v, ⟪N (X u),D X u v⟫ = 0) ∧
    (∀ v, a y (D X 0 v) = D (N ∘ X) 0 v) ∧
    (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 := by
  obtain ⟨hu,h₀,hc,hS,⟨Q,hq,hr⟩,_⟩ := (show normal_chart S y (N y) X from h)
  have hm : ∀ᶠ u in 𝓝 0, X u ∈ M₀ :=
    hS.and (hc.continuousAt.eventually (ho.mem_nhds (h₀.symm ▸ hy.2)))
  have hi : ∀ᶠ u in 𝓝 0, Function.Injective (D X u) := by
    filter_upwards [hc.eventually (by simp), hq.eventually_nhds] with u hu' hq'
    have hd := Q.hasFDerivAt.comp u ((hu'.differentiableAt (by decide)).hasFDerivAt.sub_const y)
    have he := hd.unique ((hasFDerivAt_id u).congr_of_eventuallyEq hq')
    exact Function.LeftInverse.injective (show Function.LeftInverse Q (D X u)
      from fun v => DFunLike.congr_fun he v)
  have hd := (sv_cover_normal hs hN hn h hm hi).differentiableAt one_ne_zero
  have ht : ∀ᶠ u in 𝓝 0, ∀ v, ⟪N (X u),D X u v⟫ = 0 := by
    filter_upwards [hm,hS.eventually_nhds,hc.eventually (by simp)] with u hmu hsu hcu
    exact sv_cover_tangent hsu hcu (hn _ hmu)
  have hd' : DifferentiableWithinAt ℝ N M₀ y := by
    have hv : DifferentiableAt ℝ (N ∘ X) (Q (y - y)) := by rw [sub_self,map_zero]; exact hd
    refine (hv.comp (f := fun z => Q (z - y)) y
      (Q.differentiableAt.comp y (differentiableAt_id.sub_const y))).differentiableWithinAt
      |>.congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hr] with z hz hz'
    simp only [Function.comp_apply, hz' hz.1]
  have hdX : DifferentiableWithinAt ℝ N M₀ (X 0) := by rwa [h₀]
  have hcomp := hdX.hasFDerivWithinAt.comp_hasFDerivAt 0
    (hc.differentiableAt (by decide)).hasFDerivAt hm
  obtain ⟨T,hT,hsym,hz⟩ := jo_shape_extension hc hi.self_of_nhds hd
    (hm.mono fun _ h' => (hn _ h').1) ht
  have ht₀ := ht.self_of_nhds
  rw [Function.comp_apply,h₀] at hz
  rw [h₀] at ht₀
  have he : a y = T := by
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,hv⟩ := (jo_patch_range hu hi.self_of_nhds ht₀ (w - ⟪N y,w⟫ • N y)).mp (by
      simp [inner_sub_right, real_inner_smul_right, hu])
    change fderivWithin ℝ N M₀ y (w - ⟪N y,w⟫ • N y) = T w
    rw [← hv, ← h₀, ← ContinuousLinearMap.comp_apply, ← hcomp.fderiv, ← hT, hv, map_sub,
      map_smul, hz, smul_zero, sub_zero]
  rw [he]
  exact ⟨hd,ht,hT,hsym,hz⟩

private theorem higher_window_contractions (hn : ‖n‖ = 1) (he : Orthonormal ℝ e)
    (ht : ∀ i, ⟪n,e i⟫ = 0) (hs : ∀ v w, ⟪T v,w⟫ = ⟪v,T w⟫) (hz : T n = 0)
    (F : E3 → E3 → ℝ) (y : E3) :
    let A := Matrix.of fun i j => ⟪T (e i),e j⟫
    (frameHessian (F y) n e * A).trace = ∑ i, joP F (y,n) (e i) (T (e i)) ∧
    (∑ i, ∑ j, A i j ^ 2) = ∑ i, ‖T (e i)‖ ^ 2 := by
  intro A
  have hex (i) := jo_tangent_expansion hn he ht
    (show ⟪n,T (e i)⟫ = 0 by rw [← hs,hz,inner_zero_left])
  constructor
  · simp only [A,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,frameHessian]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (joP F (y,n) (e i)) (hex i)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs (e j),real_inner_comm (T (e i)),mul_comm]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun z => ⟪T (e i),z⟫) (hex i)
    simpa only [A,Matrix.of_apply,inner_sum,real_inner_smul_right,← sq,real_inner_self_eq_norm_sq] using h

/-- The stationary frame and the intrinsic curvature on the same window. -/
theorem higher_window_fields
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hs : embedded_surface S) (hstat : massStationary F S)
    (ho : IsOpen W) (hw : W ⊆ Ω)
    (hN : ContinuousOn N M₀) (hn : ∀ z ∈ M₀, euclideanUnitNormal S z (N z)) :
    ∃ f : E3 → Fin 2 → E3,
      (∀ y ∈ M₀, ‖N y‖ = 1 ∧
        (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
        Orthonormal ℝ (f y) ∧ (∀ i, ⟪N y,f y i⟫ = 0) ∧
        joCurvature F (y,N y) (f y) (fun i => a y (f y i)) = 0) ∧
      ∀ y ∈ M₀, gapBaseCurvature S y ^ 2 = ∑ i, ‖a y (f y i)‖ ^ 2 := by
  classical
  have h (y) : ∃ t : Fin 2 → E3, y ∈ M₀ → (‖N y‖ = 1 ∧
      (∀ v w, ⟪a y v,w⟫ = ⟪v,a y w⟫) ∧ a y (N y) = 0 ∧
      Orthonormal ℝ t ∧ (∀ i, ⟪N y,t i⟫ = 0) ∧
      joCurvature F (y,N y) t (fun i => a y (t i)) = 0) ∧
      gapBaseCurvature S y ^ 2 = ∑ i, ‖a y (t i)‖ ^ 2 := by
    by_cases hy : y ∈ M₀
    · obtain ⟨n,X,hX⟩ := exists_normal_chart hs hy.1
      have hn₀ : euclideanUnitNormal S (X 0) (N y) := by rw [hX.2.1]; exact hn _ hy
      have hc : normal_chart S y (N y) X := by
        rcases hX.unit_normal_sign hn₀.1 (sv_cover_tangent hX.2.2.2.1 hX.2.2.1 hn₀) with h' | h'
        · rw [h']; exact hX
        · rw [h']; exact hX.neg
      obtain ⟨hd,ht,hT,hsym,hz⟩ := higher_window_shape hs ho hN hn hy hc
      obtain ⟨he,hperp⟩ := higher_tangent_frame hc b
      obtain ⟨htr,hsq⟩ := higher_window_contractions hc.1 he hperp hsym hz F y
      have h₀ : (N ∘ X) 0 = N y := congrArg N hc.2.1
      have hA : normalMatrix X (N ∘ X) b =
          Matrix.of (fun i j => ⟪a y ((D X 0 ∘ b) i),(D X 0 ∘ b) j⟫) := by
        ext i j
        simp only [normalMatrix, Matrix.of_apply, Function.comp_apply, hT]
      obtain ⟨V,hV,hyV,hst⟩ := hstat y ⟨hy.1,hw hy.2⟩
      have htrace := stationary_trace_of_moving_normal_on hl hb hh
        (fun z hz' w hw' => (hf z hz' w hw').of_le (by decide)) hs hV hst hyV hc
        (hw hy.2) h₀ hd ht b
      rw [hA,htr] at htrace
      refine ⟨D X 0 ∘ b,fun _ => ⟨⟨hc.1,hsym,hz,he,hperp,?_⟩,?_⟩⟩
      · unfold joCurvature
        rw [htrace]
        exact add_neg_cancel _
      · rw [hc.gapBaseCurvature_sq hs (h₀.symm ▸ hc.1) hd ht b,hA]
        exact hsq
    · exact ⟨0,fun h' => (hy h').elim⟩
  choose f hf' using h
  exact ⟨f,fun y hy => (hf' y hy).1,fun y hy => (hf' y hy).2⟩

end RemovableSingularityLean.OneSidedCurvature
