/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.PlaneProjection
public import RemovableSingularityLean.LocalGeometry.ChartIntegrandSmooth
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Grassmann graph coordinates for plane integrands

§1. In a base chart the plane is the kernel of a
covector with one coordinate fixed at one. Use the inverse metric before
lifting the covector to the normal line in the actual tangent space.
-/

public section

open Bundle Set Filter Topology Submodule
open scoped Bundle ContDiff Manifold RealInnerProductSpace InnerProductSpace

namespace RemovableSingularityLean.LocalGeometry

noncomputable section

local notation "I₃" => 𝓘(ℝ, E3)
local notation "T" => TangentSpace I₃
local notation "X" => E3 × E3
local notation "Y" => E3 × (Fin 2 → ℝ)

/-- The nonzero covector with coordinate i equal to one. -/
@[expose] def slopeCovector (i : Fin 3) (s : Fin 2 → ℝ) : E3 :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i 1 s)

@[simp] theorem slopeCovector_self (i : Fin 3) (s : Fin 2 → ℝ) :
    slopeCovector i s i = 1 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i 1 s

@[simp] theorem slopeCovector_other (i : Fin 3) (s : Fin 2 → ℝ) (j : Fin 2) :
    slopeCovector i s (i.succAbove j) = s j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 1 s j

theorem slopeCovector_ne_zero (i : Fin 3) (s : Fin 2 → ℝ) : slopeCovector i s ≠ 0 := by
  intro h
  have he := slopeCovector_self i s
  rw [h] at he
  exact zero_ne_one he

theorem slopeCovector_smooth (i : Fin 3) (s : Fin 2 → ℝ) :
    ContDiffAt ℝ ∞ (slopeCovector i) s := by
  apply (contDiffAt_piLp 2).mpr
  intro k
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j,rfl⟩
  · simp only [slopeCovector_self]
    exact contDiffAt_const
  · simp only [slopeCovector_other]
    exact (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt

/-- Dehomogenize on the open set where coordinate i is nonzero. -/
@[expose] def slopeRatios (i : Fin 3) (w : E3) : Fin 2 → ℝ :=
  fun j => w (i.succAbove j) / w i

theorem slopeRatios_smooth {i : Fin 3} {w : E3} (hw : w i ≠ 0) :
    ContDiffAt ℝ ∞ (slopeRatios i) w := by
  have hc (j : Fin 3) : ContDiffAt ℝ ∞ (fun z : E3 => z j) w :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  exact contDiffAt_pi.mpr fun j => (hc (i.succAbove j)).div (hc i) hw

theorem slopeCovector_ratios {i : Fin 3} {w : E3} (hw : w i ≠ 0) :
    slopeCovector i (slopeRatios i w) = (w i)⁻¹ • w := by
  apply PiLp.ext
  intro k
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨j,rfl⟩
  · rw [slopeCovector_self, PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hw]
  · rw [slopeCovector_other, PiLp.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    rfl


/-- For a smooth base change h, use the inverse transpose of Dh on covectors. -/
@[expose] def slopeChange (h : E3 → E3) (i j : Fin 3) (q : Y) : Y :=
  (h q.1, slopeRatios j ((fderiv ℝ h q.1).inverse.adjoint (slopeCovector i q.2)))

theorem slopeChange_smooth {h : E3 → E3} {i j : Fin 3} {q : Y}
    (hh : ContDiffAt ℝ ∞ h q.1) (hd : (fderiv ℝ h q.1).IsInvertible)
    (hj : (fderiv ℝ h q.1).inverse.adjoint (slopeCovector i q.2) j ≠ 0) :
    ContDiffAt ℝ ∞ (slopeChange h i j) q := by
  have hd' : ContDiffAt ℝ ∞ (fderiv ℝ h) q.1 := hh.fderiv_right (by simp)
  have hinv : ContDiffAt ℝ ∞ (fun x => (fderiv ℝ h x).inverse) q.1 :=
    hd.contDiffAt_map_inverse.comp q.1 hd'
  have hadj : ContDiffAt ℝ ∞ (fun x => (fderiv ℝ h x).inverse.adjoint) q.1 :=
    (ContinuousLinearMap.adjoint : (E3 →L[ℝ] E3) ≃ₗᵢ[ℝ] (E3 →L[ℝ] E3)).contDiff.contDiffAt.comp q.1 hinv
  have ht := (hadj.comp q contDiffAt_fst).clm_apply
    ((slopeCovector_smooth i q.2).comp q contDiffAt_snd)
  have hr := slopeRatios_smooth hj
  have hc := hr.comp q ht
  exact (hh.comp q contDiffAt_fst).prodMk hc

/-- This transition represents the very same plane in the new tangent coordinates. -/
theorem slopeChange_kernel {h : E3 → E3} {i j : Fin 3} {q : Y}
    (hd : (fderiv ℝ h q.1).IsInvertible)
    (hj : (fderiv ℝ h q.1).inverse.adjoint (slopeCovector i q.2) j ≠ 0) (v : E3) :
    ⟪slopeCovector j (slopeChange h i j q).2, fderiv ℝ h q.1 v⟫ = 0 ↔
      ⟪slopeCovector i q.2,v⟫ = 0 := by
  dsimp only [slopeChange]
  rw [slopeCovector_ratios hj,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,
    hd.inverse_apply_self, mul_eq_zero]
  exact or_iff_right (inv_ne_zero hj)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => T x)]
  {e : OpenPartialHomeomorph N E3}

theorem slopeRaised_ne_zero (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (i : Fin 3)
    {q : Y} (hq : q.1 ∈ e.target) :
    chartNormal e q.1 (slopeCovector i q.2) ≠ 0 := by
  intro hz
  have hi := (chartNormal_bijective (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hq).1
  exact slopeCovector_ne_zero i q.2 (hi (hz.trans (map_zero _).symm))

omit [IsManifold I₃ ∞ N] in
theorem slopeNormalized_unit {x : N} {v : T x} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The plane in the actual metric bundle represented by a base point and two slopes. -/
@[expose] def slopePlane (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (i : Fin 3)
    (q : Y) (hq : q.1 ∈ e.target) : PlaneAt (e.symm q.1) :=
  normalPlane _ _ (slopeNormalized_unit (slopeRaised_ne_zero he i (q := q) hq))

theorem slopePlane_val (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (i : Fin 3)
    (q : Y) (hq : q.1 ∈ e.target) :
    (slopePlane he i q hq).val = (ℝ ∙ chartNormal e q.1 (slopeCovector i q.2))ᗮ := by
  let v := chartNormal e q.1 (slopeCovector i q.2)
  have hn : ‖v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (slopeRaised_ne_zero he i (q := q) hq))
  change (ℝ ∙ ‖v‖⁻¹ • v)ᗮ = (ℝ ∙ v)ᗮ
  rw [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn)]

/-- The graph has free coordinates j ≠ i and dependent coordinate i. -/
theorem mem_slopePlane_iff (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (i : Fin 3)
    (q : Y) (hq : q.1 ∈ e.target) (v : E3) :
    chartLift e q.1 v ∈ (slopePlane he i q hq).val ↔
      v i = -∑ j : Fin 2, q.2 j * v (i.succAbove j) := by
  rw [slopePlane_val, mem_orthogonal_singleton_iff_inner_right,
    inner_chartNormal_chartLift (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hq,
    PiLp.inner_apply, Fin.sum_univ_succAbove _ i]
  simp only [Real.inner_apply, slopeCovector_self, one_mul, slopeCovector_other,
    eq_neg_iff_add_eq_zero]

section

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]
  {F : (x : N) → PlaneAt x → ℝ}

/-- The smooth expression in the 3 + 2 Grassmann coordinates exists
on the entire open target of each graph chart. -/
theorem slopePlane_density (hf : plane_integrand_smooth F)
    (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N) (i : Fin 3) :
    ∃ f : Y → ℝ, ∀ q : Y, ∀ hq : q.1 ∈ e.target,
      f q = F (e.symm q.1) (slopePlane he i q hq) ∧ ContDiffAt ℝ 3 f q := by
  obtain ⟨G,hext,_⟩ := existsUnique_normal_integrand F
  let v := fun q : Y => chartNormal e q.1 (slopeCovector i q.2)
  refine ⟨fun q => G (e.symm q.1) (v q) / ‖v q‖, ?_⟩
  intro q hq
  have hn : v q ≠ 0 := slopeRaised_ne_zero he i (q := q) hq
  constructor
  · have hh := hext _ _ (slopeNormalized_unit hn) ‖v q‖
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn), abs_norm] at hh
    dsimp only
    rw [hh, mul_comm, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hn)]
    rfl
  · have hq' : ContDiffAt ℝ 4 (fun w : Y => (w.1, slopeCovector i w.2)) q :=
      contDiffAt_fst.prodMk (((slopeCovector_smooth i q.2).of_le (by simp :
        (4 : ℕ∞ω) ≤ ∞)).comp q contDiffAt_snd)
    have hv : ContMDiffAt 𝓘(ℝ, Y) (I₃).tangent 4
        (fun w => (⟨e.symm w.1,v w⟩ : TangentBundle I₃ N)) q :=
      (contMDiffAt_chartNormal (contMDiffOn_of_mem_maximalAtlas he)
        (contMDiffOn_symm_of_mem_maximalAtlas he) hq (slopeCovector i q.2)).comp q hq'.contMDiffAt
    have hnorm : ContDiffAt ℝ 4 (fun w => ‖v w‖) q := by
      have hh : ContDiffAt ℝ 4 (fun w => ⟪v w,v w⟫) q := (hv.inner_bundle hv).contDiffAt
      simp_rw [real_inner_self_eq_norm_sq] at hh
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hh.sqrt
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
    have h34 : (3 : ℕ∞ω) ≤ 4 := by norm_cast
    exact (((hext.smooth_iff.mp hf) _ _ hn).comp q (hv.of_le h34)).contDiffAt.div
      (hnorm.of_le h34) (norm_ne_zero_iff.mpr hn)

end

variable {F : (x : N) → PlaneAt x → ℝ}

private theorem raised_coordinates (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    {b : E3} (hb : b ∈ e.target) (n : T (e.symm b)) :
    chartNormal e b (chartMetric e b (mfderiv I₃ I₃ e (e.symm b) n)) = n := by
  have hu := contMDiffOn_of_mem_maximalAtlas he
  have hs := contMDiffOn_symm_of_mem_maximalAtlas he
  have hd : e.MDifferentiable I₃ I₃ :=
    ⟨hu.mdifferentiableOn (by simp), hs.mdifferentiableOn (by simp)⟩
  erw [chartNormal, ContinuousLinearMap.comp_apply, (chartMetric_isInvertible hu hs hb).inverse_apply_self]
  apply hd.mfderiv_injective (e.map_target hb)
  exact DFunLike.congr_fun (hd.comp_symm_deriv hb) _

private theorem covector_nonzero (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    {x : N} (hx : x ∈ e.source) {n : T x} (hn : ‖n‖ = 1) :
    chartMetric e (e x) (mfderiv I₃ I₃ e x n) ≠ 0 := by
  obtain ⟨b,hb,rfl⟩ : ∃ b ∈ e.target, e.symm b = x := ⟨e x,e.map_source hx,e.left_inv hx⟩
  rw [e.right_inv hb]
  intro hz
  have hh := raised_coordinates he hb n
  erw [hz, map_zero] at hh
  exact norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero) hh.symm


private theorem slopePlane_back (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
    {x : N} {b : E3} (hb : b ∈ e.target) (hx : x = e.symm b)
    {n : T x} (hn : ‖n‖ = 1) {i : Fin 3}
    (hi : chartMetric e b (mfderiv I₃ I₃ e x n) i ≠ 0) :
    F x (normalPlane x n hn) =
      F (e.symm b) (slopePlane he i
        (b, slopeRatios i (chartMetric e b (mfderiv I₃ I₃ e x n))) hb) := by
  subst x
  apply congrArg (F (e.symm b))
  apply Subtype.ext
  rw [slopePlane_val]
  dsimp only
  erw [slopeCovector_ratios hi,map_smul,raised_coordinates he hb n,
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hi))]
  rfl

variable [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => T x)]

/-- A function on actual planes passes the projection tests exactly when
its expressions in the ordinary graph charts are C³. -/
theorem plane_integrand_smooth_iff_slope :
    plane_integrand_smooth F ↔
      ∀ (e : OpenPartialHomeomorph N E3) (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
        (i : Fin 3), ∃ f : Y → ℝ, ∀ q : Y, ∀ hq : q.1 ∈ e.target,
          f q = F (e.symm q.1) (slopePlane he i q hq) ∧ ContDiffAt ℝ 3 f q := by
  constructor
  · exact fun hf _ he i => slopePlane_density hf he i
  intro hf y P a hP
  obtain ⟨n,hc,hn⟩ := hP.local_normal
  let e := chartAt E3 (y a)
  have he : e ∈ IsManifold.maximalAtlas I₃ ∞ N := IsManifold.chart_mem_maximalAtlas (y a)
  have ha : y a ∈ e.source := mem_chart_source E3 (y a)
  have hd := contMDiffAt_of_mem_maximalAtlas he ha
  have ht : ContMDiffAt (I₃).tangent (I₃).tangent 3 (tangentMap I₃ I₃ e) ⟨y a, n a⟩ :=
    hd.contMDiffAt_tangentMap (by simp)
  let u := fun z : X => (mfderiv I₃ I₃ e (y z) (n z) : E3)
  have hc' : ContMDiffAt 𝓘(ℝ, X) (I₃).tangent 3
      (fun z => (⟨y z,n z⟩ : TangentBundle I₃ N)) a := hc
  have htc := ht.comp a hc'
  have hu' := (contMDiff_snd_tangentBundle_modelSpace (n := 3) E3 I₃).contMDiffAt.comp a htc
  have hu : ContDiffAt ℝ 3 u a := hu'.contDiffAt
  have hb : ContDiffAt ℝ 3 (fun z => e (y z)) a :=
    ((hd.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp a hP.1).contDiffAt
  let w := fun z : X => chartMetric e (e (y z)) (u z)
  have hM : ContDiffAt ℝ 3 (chartMetric e) (e (y a)) :=
    (contDiffAt_chartMetric (contMDiffOn_symm_of_mem_maximalAtlas he)
      (e.map_source ha)).of_le (by norm_cast)
  have hMw := (hM.comp a hb).clm_apply hu
  have hw : ContDiffAt ℝ 3 w a := hMw
  obtain ⟨hna,_⟩ := hn.self_of_nhds
  have hne : w a ≠ 0 := covector_nonzero he ha hna
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, w a i ≠ 0 := by
    by_contra! h
    exact hne (PiLp.ext h)
  let q := fun z => (e (y z), slopeRatios i (w z))
  have hq : ContDiffAt ℝ 3 q a :=
    hb.prodMk (((slopeRatios_smooth hi).of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).comp a hw)
  obtain ⟨f,hf'⟩ := hf e he i
  have hfa := (hf' (q a) (e.map_source ha)).2
  refine (hfa.comp a hq).congr_of_eventuallyEq ?_
  have hwi := ((contDiffAt_piLp 2).mp hw i).continuousAt.eventually_ne hi
  filter_upwards [hn,hwi,hP.1.continuousAt.eventually (e.open_source.mem_nhds ha)]
    with z hz hzi hy
  obtain ⟨hnz,hPz⟩ := hz
  change F (y z) (P z) = f (q z)
  rw [← hPz, (hf' (q z) (e.map_source hy)).1]
  exact slopePlane_back he (e.map_source hy) (e.left_inv hy).symm hnz hzi

/-- The project hypothesis expressed entirely on graph charts, with the
same simultaneous H1–H3 witness and the original horizontal slot order. -/
theorem elliptic_integrand_iff_slope {G : (x : N) → T x → ℝ}
    (h : extends_plane_integrand G F) :
    elliptic_integrand G ↔
      (∀ (e : OpenPartialHomeomorph N E3) (he : e ∈ IsManifold.maximalAtlas I₃ ∞ N)
        (i : Fin 3), ∃ f : Y → ℝ, ∀ q : Y, ∀ hq : q.1 ∈ e.target,
          f q = F (e.symm q.1) (slopePlane he i q hq) ∧ ContDiffAt ℝ 3 f q) ∧
      ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ (∀ x, ∀ P : PlaneAt x, l ≤ F x P ∧ F x P ≤ l⁻¹) ∧
        ∀ x, ∀ n : T x, ‖n‖ = 1 → mixed_derivatives_bounded G x n l⁻¹ ∧
          ∀ v : T x, ⟪n,v⟫ = 0 →
            l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v := by
  rw [h.elliptic_iff, plane_integrand_smooth_iff_slope]

end

end RemovableSingularityLean.LocalGeometry
