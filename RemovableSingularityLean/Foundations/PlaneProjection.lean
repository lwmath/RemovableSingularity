/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.PlaneEnergy
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Local unit normals from orthogonal projections

§1. A plane is specified without orientation. Project one
local tangent field onto its normal line and normalize near the point
where that projection is nonzero.
-/

public section

open Bundle Set Filter Topology Submodule FiberBundle
open scoped Bundle ContDiff Manifold RealInnerProductSpace InnerProductSpace

namespace RemovableSingularityLean

local notation "I₃" => 𝓘(ℝ, E3)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "X" => E3 × E3
local notation "I₆" => 𝓘(ℝ, X)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

variable {y : X → N} {v : (z : X) → TangentSpace I₃ (y z)} {a : X}

omit [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
private theorem plane_smul {f : X → ℝ} (hf : ContDiffAt ℝ 3 f a)
    (hv : ContMDiffAt I₆ ((I₃).prod I₃) 3 (fun z => (⟨y z,v z⟩ : TangentBundle I₃ N)) a) :
    ContMDiffAt I₆ ((I₃).prod I₃) 3
      (fun z => (⟨y z,f z • v z⟩ : TangentBundle I₃ N)) a := by
  obtain ⟨hb,hw⟩ := contMDiffAt_totalSpace_iff.mp hv
  refine contMDiffAt_totalSpace_iff.mpr ⟨hb,?_⟩
  let e := trivializationAt E3 (fun p : N => TangentSpace I₃ p) (y a)
  have hy : ContinuousAt y a := hb.continuousAt
  refine (hf.contMDiffAt.smul hw).congr_of_eventuallyEq ?_
  filter_upwards [hy.eventually (e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E3 (fun p : N => TangentSpace I₃ p) (y a)))] with z hz
  exact (e.linear ℝ hz).2 (f z) (v z)

private theorem plane_norm
    (hv : ContMDiffAt I₆ ((I₃).prod I₃) 3 (fun z => (⟨y z,v z⟩ : TangentBundle I₃ N)) a)
    (hne : v a ≠ 0) : ContDiffAt ℝ 3 (fun z => ‖v z‖) a := by
  let : IsContMDiffRiemannianBundle I₃ 3 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  have h : ContDiffAt ℝ 3 (fun z => ⟪v z,v z⟫) a := (hv.inner_bundle hv).contDiffAt
  simp_rw [real_inner_self_eq_norm_sq] at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

/-- The orthogonal projection onto the moving normal line takes any C³
test vector over the same base map to a C³ vector at the given point. -/
@[expose] def plane_smooth_at (y : X → N) (P : (z : X) → PlaneAt (y z)) (a : X) : Prop :=
  ContMDiffAt I₆ I₃ 3 y a ∧
  ∀ w : (z : X) → TangentSpace I₃ (y z),
    ContMDiffAt I₆ ((I₃).prod I₃) 3 (fun z => (⟨y z,w z⟩ : TangentBundle I₃ N)) a →
    ContMDiffAt I₆ ((I₃).prod I₃) 3
      (fun z => (⟨y z,(P z).valᗮ.starProjection (w z)⟩ : TangentBundle I₃ N)) a

variable {P : (z : X) → PlaneAt (y z)}

omit [IsManifold I₃ ∞ N] [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
private theorem plane_line {x : N} (p : PlaneAt x) :
    Module.finrank ℝ p.valᗮ = 1 := by
  have he := p.val.finrank_add_finrank_orthogonal
  rw [p.property, tangent_dimension] at he
  omega

theorem plane_smooth_at.local_normal (h : plane_smooth_at y P a) :
    ∃ n : (z : X) → TangentSpace I₃ (y z),
      ContMDiffAt I₆ ((I₃).prod I₃) 3 (fun z => (⟨y z,n z⟩ : TangentBundle I₃ N)) a ∧
      ∀ᶠ z in 𝓝 a, ∃ hn : ‖n z‖ = 1, normalPlane (y z) (n z) hn = P z := by
  obtain ⟨m,hm,he⟩ := exists_normal_of_plane (P a)
  let w := fun z => FiberBundle.extend E3 m (y z)
  let b := fun z => (P z).valᗮ.starProjection (w z)
  have hb := h.2 w ((FiberBundle.contMDiffAt_extend (k := 3) I₃ E3 m).comp a h.1)
  have hma : b a = m := by
    simp only [b,w,FiberBundle.extend_apply_self,← he,normalPlane,orthogonal_orthogonal]
    exact starProjection_eq_self_iff.mpr (mem_span_singleton_self m)
  have hne : b a ≠ 0 := norm_ne_zero_iff.mp (by rw [hma,hm]; norm_num)
  have hr := plane_norm (v := b) hb hne
  refine ⟨fun z => ‖b z‖⁻¹ • b z,plane_smul (hr.inv (norm_ne_zero_iff.mpr hne)) hb,?_⟩
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds (norm_pos_iff.mpr hne))] with z hz
  have hz' : b z ≠ 0 := norm_pos_iff.mp hz
  let n := ‖b z‖⁻¹ • b z
  have hunit : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz')]
  refine ⟨hunit,Subtype.ext ?_⟩
  have hmem : n ∈ (P z).valᗮ :=
    (P z).valᗮ.smul_mem _ ((P z).valᗮ.starProjection_apply_mem (w z))
  have heq : ℝ ∙ n = (P z).valᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hmem)
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero)),plane_line]
  change (ℝ ∙ n)ᗮ = (P z).val
  rw [heq,orthogonal_orthogonal]

/-- Conversely a local C³ lift makes the actual orthogonal projector C³. -/
theorem plane_smooth_at_of_normal
    (hv : ContMDiffAt I₆ ((I₃).prod I₃) 3 (fun z => (⟨y z,v z⟩ : TangentBundle I₃ N)) a)
    (he : ∀ᶠ z in 𝓝 a, ∃ hn : ‖v z‖ = 1, normalPlane (y z) (v z) hn = P z) :
    plane_smooth_at y P a := by
  let : IsContMDiffRiemannianBundle I₃ 3 E3 (fun x : N => TangentSpace I₃ x) :=
    IsContMDiffRiemannianBundle.of_le (n := 4) (by norm_cast)
  refine ⟨(contMDiffAt_totalSpace_iff.mp hv).1,?_⟩
  intro w hw
  refine (plane_smul (v := v) (hv.inner_bundle hw).contDiffAt hv).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  obtain ⟨hn,heq⟩ := hz
  simp only [← heq,normalPlane,orthogonal_orthogonal,starProjection_unit_singleton ℝ hn]

variable {G : (x : N) → TangentSpace I₃ x → ℝ} {F : (x : N) → PlaneAt x → ℝ}

/-- Plane regularity tested on local families of orthogonal projections.
Six real parameters suffice, since this includes the tangent bundle charts. -/
@[expose] def plane_integrand_smooth (F : (x : N) → PlaneAt x → ℝ) : Prop :=
  ∀ (y : X → N) (P : (z : X) → PlaneAt (y z)) (a : X), plane_smooth_at y P a →
    ContDiffAt ℝ 3 (fun z => F (y z) (P z)) a

private theorem plane_normalized_family
    (hv : ContMDiffAt I₆ ((I₃).prod I₃) 3 (fun z => (⟨y z,v z⟩ : TangentBundle I₃ N)) a)
    (hne : v a ≠ 0) :
    ∃ P : (z : X) → PlaneAt (y z), plane_smooth_at y P a ∧
      ∀ᶠ z in 𝓝 a, ∃ hn : ‖‖v z‖⁻¹ • v z‖ = 1, normalPlane (y z) _ hn = P z := by
  classical
  have hex (z : X) : Nonempty (PlaneAt (y z)) := by
    obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ (TangentSpace I₃ (y z)) by rw [tangent_dimension]; decide)
    exact ⟨normalPlane _ (‖w‖⁻¹ • w) (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)])⟩
  let n := fun z => ‖v z‖⁻¹ • v z
  let P := fun z => if h : ‖n z‖ = 1 then normalPlane (y z) (n z) h else (hex z).some
  have hr := plane_norm hv hne
  have he : ∀ᶠ z in 𝓝 a, ∃ hn : ‖n z‖ = 1, normalPlane (y z) _ hn = P z := by
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds (norm_pos_iff.mpr hne))] with z hz
    have hu : ‖n z‖ = 1 := by
      unfold n
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (ne_of_gt hz)]
    exact ⟨hu,(dite_eq_left hu).symm⟩
  exact ⟨P,plane_smooth_at_of_normal (v := n)
    (plane_smul (hr.inv (norm_ne_zero_iff.mpr hne)) hv) he,he⟩

/-- Smoothness off zero and smoothness on unoriented planes agree
for the even one-homogeneous extension, without any extra derivative. -/
theorem extends_plane_integrand.smooth_iff (h : extends_plane_integrand G F) :
    plane_integrand_smooth F ↔ ∀ (x : N) (v : TangentSpace I₃ x), v ≠ 0 →
      ContMDiffAt ((I₃).prod I₃) I₁ 3
        (fun q : TangentBundle I₃ N => G q.1 q.2) ⟨x,v⟩ := by
  constructor
  · intro hF x w hw
    let q : TangentBundle I₃ N := ⟨x,w⟩
    let e := extChartAt ((I₃).prod I₃) q
    let a := e q
    let y := fun z => (e.symm z).1
    let v := fun z => (e.symm z).2
    have he : e.symm (e q) = q := e.left_inv (mem_extChartAt_source q)
    have hne : v a ≠ 0 := by
      change (e.symm (e q)).2 ≠ 0
      rw [he]
      exact hw
    have hv : ContMDiffAt I₆ ((I₃).prod I₃) 3 e.symm a := by
      have hh := contMDiffWithinAt_extChartAt_symm_range_self (I := (I₃).prod I₃) (n := 3) q
      rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ,
        univ_prod_univ,contMDiffWithinAt_univ] at hh
      exact hh
    obtain ⟨P,hP,hrep⟩ := plane_normalized_family (v := v) (y := y) hv hne
    rw [contMDiffAt_iff_source]
    apply ContMDiffAt.contMDiffWithinAt
    refine ((plane_norm (y := y) (v := v) hv hne).mul (hF y P a hP)).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hrep] with z hz
    obtain ⟨hn,heq⟩ := hz
    change G (y z) (v z) = ‖v z‖ * F (y z) (P z)
    have hpos : v z ≠ 0 := by
      intro hzero
      simp [hzero] at hn
    have hext := h (y z) _ hn ‖v z‖
    rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hpos),abs_norm,heq] at hext
  · intro hG y P a hp
    obtain ⟨n,hc,he⟩ := hp.local_normal
    obtain ⟨hu,_⟩ := he.self_of_nhds
    have hn : n a ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    refine ((hG _ _ hn).comp a hc).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    obtain ⟨hn,heq⟩ := hz
    exact (congrArg (F (y z)) heq.symm).trans (h.unit _ _ hn).symm

omit [IsManifold I₃ ∞ N] [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
private theorem plane_direction (x : N) (v : TangentSpace I₃ x) :
    ∃ (n : TangentSpace I₃ x) (t : ℝ), ‖n‖ = 1 ∧ v = t • n := by
  by_cases hv : v = 0
  · obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ (TangentSpace I₃ x) by rw [tangent_dimension]; decide)
    exact ⟨‖w‖⁻¹ • w,0,by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)],by rw [hv,zero_smul]⟩
  exact ⟨‖v‖⁻¹ • v,‖v‖,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)],(smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v).symm⟩

omit [IsManifold I₃ ∞ N] [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
/-- The extension from an arbitrary plane integrand is uniquely determined,
including on the zero section. -/
theorem existsUnique_normal_integrand (F : (x : N) → PlaneAt x → ℝ) :
    ∃! G, extends_plane_integrand G F := by
  choose n t hn using plane_direction (N := N)
  let G := fun x v => |t x v| * F x (normalPlane x (n x v) (hn x v).1)
  have he : extends_plane_integrand G F := by
    intro x m hm r
    let v := r • m
    have hv : r • m = t x v • n x v := (hn x v).2
    have ht : |t x v| = |r| := by
      simpa only [norm_smul, Real.norm_eq_abs, hm, (hn x v).1,mul_one] using
        congrArg norm hv.symm
    change |t x v| * _ = _
    rw [ht]
    by_cases hr : r = 0
    · simp [hr]
    have hne : t x v ≠ 0 := abs_ne_zero.mp (ht.trans_ne (abs_ne_zero.mpr hr))
    have hline : ℝ ∙ n x v = ℝ ∙ m := by
      rw [← span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hne),
        ← hv,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr)]
    have hp : normalPlane x (n x v) (hn x v).1 = normalPlane x m hm :=
      Subtype.ext (congrArg (fun L : Submodule ℝ (TangentSpace I₃ x) => Lᗮ) hline)
    rw [hp]
  refine ⟨G,he,?_⟩
  intro G' he'
  funext x v
  obtain ⟨w,r,hw,rfl⟩ := plane_direction x v
  exact (he' x w hw r).trans (he x w hw r).symm

/-- The same λ works for the project predicate and the plane hypotheses.
The mixed derivatives in both statements use the same horizontal convention. -/
theorem extends_plane_integrand.elliptic_iff (h : extends_plane_integrand G F) :
    elliptic_integrand G ↔ plane_integrand_smooth F ∧
      ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ (∀ x, ∀ P : PlaneAt x, l ≤ F x P ∧ F x P ≤ l⁻¹) ∧
        ∀ x, ∀ n : TangentSpace I₃ x, ‖n‖ = 1 → mixed_derivatives_bounded G x n l⁻¹ ∧
          ∀ v : TangentSpace I₃ x, ⟪n,v⟫ = 0 →
            l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (G x)) n v v := by
  constructor
  · rintro ⟨_,hg,l,hl,hl',hb⟩
    exact ⟨h.smooth_iff.mpr hg,l,hl,hl',(h.comparable_iff l).mpr fun x n hn => (hb x n hn).1,
      fun x n hn => (hb x n hn).2⟩
  rintro ⟨hf,l,hl,hl',hc,hb⟩
  refine ⟨?_,h.smooth_iff.mp hf,l,hl,hl',fun x n hn =>
    ⟨(h.comparable_iff l).mp hc x n hn,hb x n hn⟩⟩
  intro x v t
  obtain ⟨w,r,hw,rfl⟩ := plane_direction x v
  rw [smul_smul,h x w hw,h x w hw,abs_mul,mul_assoc]

end RemovableSingularityLean
