/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCircleCorner
public import RemovableSingularityLean.IntrinsicFlux.FluxArcFTC
public import RemovableSingularityLean.IntrinsicFlux.FluxArcNormal
public import RemovableSingularityLean.IntrinsicFlux.FluxNormalChart
public import RemovableSingularityLean.OneSidedCurvature.TubeOrientation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Positivity
import RemovableSingularityLean.RemovalCriteria.SlideDisksEnergy
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

public section

/-!
# Comparing one turn with a rotation

§7. At time t, rotate the current position
through the remaining angle about the current normal. The derivative of
this predicted endpoint has only terms containing the derivative of the
normal. This proof includes nonzero axial components and stationary points.
-/

namespace RemovableSingularityLean.StableRemoval

open Set MeasureTheory IntrinsicFlux OneSidedCurvature
open scoped Real RealInnerProductSpace

variable {a b : ℝ} {X n : ℝ → E3}

/-- The radius is constant on an orbit of the angular vector field. -/
theorem full_turn_radius (hx : ContinuousOn X (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt X (tubeCross (n t) (X t)) t) :
    ∀ t ∈ Icc a b, ‖X t‖ = ‖X a‖ := by
  intro t ht
  have hc : ContinuousOn (fun s => ⟪X s,X s⟫) (Icc a t) :=
    (hx.inner (𝕜 := ℝ) hx).mono (Icc_subset_Icc le_rfl ht.2)
  have he (s) (hs : s ∈ Ioo a t) : HasDerivAt (fun u => ⟪X u,X u⟫) 0 s := by
    have h := hd s ⟨hs.1,hs.2.trans_le ht.2⟩
    refine (h.inner ℝ h).congr_deriv ?_
    simp [EuclideanSpace.inner_eq_star_dotProduct, tubeCross]
    rw [dotProduct_comm,dot_cross_self]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0)
    ht.1 hc he intervalIntegrable_const
  rw [intervalIntegral.integral_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp h.symm)

/-- In particular the velocity vanishes exactly in the axial directions
away from the origin. -/
theorem full_turn_speed {x m : E3} (hx : x ≠ 0) (hm : ‖m‖ = 1) :
    ‖tubeCross m x‖ = ‖x‖ * Real.sqrt (1 - (⟪x,m⟫ / ‖x‖) ^ 2) := by
  have hr := norm_pos_iff.mpr hx
  have ha : |⟪x,m⟫| ≤ ‖x‖ := by simpa only [hm,mul_one] using abs_real_inner_le_norm x m
  have hh : (⟪x,m⟫ / ‖x‖) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr), one_mul]
    exact sq_le_sq.mpr (ha.trans (le_abs_self _))
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le (Real.sqrt_nonneg _))).mp
  rw [tubeCross_norm_sq, hm, one_pow, one_mul, real_inner_comm x m, mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hh), div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']

private theorem full_turn_error_norm {m x d : E3} (hm : ‖m‖ = 1) :
    max ‖-(⟪m,x⟫ • d + ⟪d,x⟫ • m)‖ ‖tubeCross d x‖ ≤ 2 * ‖x‖ * ‖d‖ := by
  have h := abs_real_inner_le_norm m x
  rw [hm,one_mul] at h
  refine max_le ?_ ?_
  · rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hm,mul_one]
    linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg d), abs_real_inner_le_norm d x]
  have he : ‖tubeCross d x‖ ≤ ‖d‖ * ‖x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [tubeCross_norm_sq, mul_pow]
    exact sub_le_self _ (sq_nonneg _)
  linarith only [he,norm_nonneg (tubeCross d x)]

/-- The change of the predicted endpoint is controlled by the rate of
change of the axis. The prediction uses the unnormalized projection of
the current position into the tangent plane. -/
theorem full_turn_prediction {t : ℝ} {d : E3} (T : ℝ)
    (hx : HasDerivAt X (tubeCross (n t) (X t)) t) (hn : HasDerivAt n d t)
    (hm : ‖n t‖ = 1) :
    let e := fun s => X s - ⟪n s,X s⟫ • n s
    let w := fun s => tubeCross (n s) (X s)
    let F := fun s => fluxCircle 1 (T-s) (X s) (e s) (w s)
    HasDerivAt F (deriv F t) t ∧ ‖deriv F t‖ ≤ 6 * ‖X t‖ * ‖d‖ := by
  intro e w F
  let A := -(⟪n t,X t⟫ • d + ⟪d,X t⟫ • n t)
  let B := tubeCross d (X t)
  have ho : ⟪n t,tubeCross (n t) (X t)⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, tubeCross]
    rw [dotProduct_comm,dot_self_cross]
  have he : HasDerivAt e ((1 / (1 : ℝ)) • w t + A) t := by
    have h := hx.sub ((hn.inner ℝ hx).smul hn)
    rw [ho,zero_add] at h
    simpa only [div_one,one_smul,sub_eq_add_neg] using! h
  have hw : HasDerivAt w ((-(1 / (1 : ℝ))) • e t + B) t := by
    have h := (tubeCrossL.hasFDerivAt.comp_hasDerivAt (l := tubeCrossL) t hn).clm_apply hx
    change HasDerivAt w (B + tubeCross (n t) (tubeCross (n t) (X t))) t at h
    rw [tubeCross_cross,real_inner_self_eq_norm_sq,hm,one_pow,one_smul] at h
    rw [div_one,neg_smul,one_smul,show -e t = ⟪n t,X t⟫ • n t - X t from neg_sub _ _,add_comm]
    exact h
  have hd := flux_circle_deriv zero_lt_one T (x := X) (v := w) hx he hw
  refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
  unfold F
  rw [hd.deriv]
  refine (flux_circle_norm zero_lt_one (T-t) A B).trans ?_
  have hnorm : max ‖A‖ ‖B‖ ≤ 2 * ‖X t‖ * ‖d‖ := full_turn_error_norm hm
  linarith only [hnorm]

end RemovableSingularityLean.StableRemoval

/-!
# Endpoint estimates for the spherical flow

§7. Along a solution of X' = n × X the
normal increment is the integral of the shape applied to the velocity.
Its norm is bounded by the accumulated scaled curvature. A comparison
with the remaining rotation gives the return error of the position.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology MeasureTheory IntrinsicFlux OneSidedCurvature LocalGeometry RemovalCriteria
open scoped Real RealInnerProductSpace

variable {X : ℝ → E3} {S : Set E3} {N : E3 → E3}

private theorem full_turn_increment {a b : ℝ} {Y V : ℝ → E3} {K : ℝ → ℝ}
    (hab : a ≤ b) (hy : ContinuousOn Y (Icc a b)) (hk : ContinuousOn K (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt Y (V t) t ∧ ‖V t‖ ≤ K t) :
    IntegrableOn V (Ioc a b) ∧ (∫ t in Ioc a b, V t) = Y b - Y a ∧
      ‖Y b - Y a‖ ≤ ∫ t in Ioc a b, K t := by
  obtain ⟨hi,he⟩ := flux_arc_ftc hab hy hk hd
  refine ⟨hi,he,?_⟩
  rw [← he]
  apply norm_integral_le_of_norm_le (hk.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hd t ht).2

/-- The angular derivative of the normal, including its bound at a stationary point. -/
theorem full_turn_normal_rate {a b : ℝ} (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hm : MapsTo X (Icc a b) S)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt X (tubeCross (N (X t)) (X t)) t) :
    let V := fun t => svShape S N (X t) (tubeCross (N (X t)) (X t))
    ∀ t ∈ Ioo a b, HasDerivAt (N ∘ X) (V t) t ∧
      ‖V t‖ ≤ ‖X t‖ * gapBaseCurvature S (X t) := by
  intro V t ht
  have he : ∀ᶠ u in 𝓝 t, X u ∈ S :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hu => hm (Ioo_subset_Icc_self hu)
  have hy := he.self_of_nhds
  obtain ⟨hV,hb⟩ := flux_arc_normal hs (hd t ht) he ⟨hc _ hy,
    by filter_upwards [self_mem_nhdsWithin] with x hx using hn x hx⟩
  refine ⟨hV,hb.trans ?_⟩
  rw [mul_comm ‖X t‖]
  refine mul_le_mul_of_nonneg_left ?_ (gapBaseCurvature_nonneg _ _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [tubeCross_norm_sq, (hn _ hy).1, one_pow, one_mul]
  exact sub_le_self _ (sq_nonneg _)

/-- The same curvature integral controls both endpoints. No lower bound
for the angular speed or the curvature radius is used. -/
theorem full_turn_orbit (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hx : ContinuousOn X (Icc 0 (2 * π))) (hm : MapsTo X (Icc 0 (2 * π)) S)
    (hd : ∀ t ∈ Ioo 0 (2 * π), HasDerivAt X (tubeCross (N (X t)) (X t)) t) :
    let T := 2 * π
    let V := fun t => svShape S N (X t) (tubeCross (N (X t)) (X t))
    let K := fun t => ‖X t‖ * gapBaseCurvature S (X t)
    let Δ := ∫ t in Ioc 0 T, K t
    (∀ t ∈ Icc 0 T, ‖X t‖ = ‖X 0‖) ∧ IntegrableOn K (Ioc 0 T) ∧
      IntegrableOn V (Ioc 0 T) ∧ (∫ t in Ioc 0 T, V t) = N (X T) - N (X 0) ∧
      ‖N (X T) - N (X 0)‖ ≤ Δ ∧ ‖X T - X 0‖ ≤ 6 * ‖X 0‖ * Δ := by
  intro T V K Δ
  have hT : 0 ≤ T := mul_nonneg zero_le_two Real.pi_pos.le
  let n := N ∘ X
  have hN : ContinuousOn n (Icc 0 T) := hc.comp hx hm
  have hr := full_turn_radius (n := n) hx hd
  have hK : ContinuousOn K (Icc 0 T) :=
    hx.norm.mul ((continuousOn_gapBaseCurvature hs).comp hx hm)
  have hV := full_turn_normal_rate hs hc hn hm hd
  obtain ⟨hi,he,hb⟩ := full_turn_increment hT hN hK hV
  refine ⟨hr,hK.integrableOn_Icc.mono_set Ioc_subset_Icc_self,hi,he,hb,?_⟩
  let e := fun s => X s - ⟪n s,X s⟫ • n s
  let w := fun s => tubeCross (n s) (X s)
  let F := fun s => fluxCircle 1 (T-s) (X s) (e s) (w s)
  have hF : ContinuousOn F (Icc 0 T) := by
    have hc' : Continuous (fun t => (T-t)/1) :=
      (continuous_const.sub continuous_id).div_const _
    have he' : ContinuousOn e (Icc 0 T) := hx.sub ((hN.inner (𝕜 := ℝ) hx).smul hN)
    have hw : ContinuousOn w (Icc 0 T) :=
      (tubeCrossL.continuous.comp_continuousOn hN).clm_apply hx
    have h1 : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
    exact hx.add (h1.continuousOn.smul
      ((((Real.continuous_cos.comp hc').sub h1).continuousOn.smul he').add
        ((Real.continuous_sin.comp hc').continuousOn.smul hw)))
  have hD (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt F (deriv F t) t ∧ ‖deriv F t‖ ≤ 6 * ‖X 0‖ * K t := by
    have htt := Ioo_subset_Icc_self ht
    obtain ⟨hd',hb'⟩ := full_turn_prediction (n := n) T (hd t ht) (hV t ht).1 (hn _ (hm htt)).1
    rw [hr t htt] at hb'
    exact ⟨hd', hb'.trans (mul_le_mul_of_nonneg_left (hV t ht).2 (by positivity))⟩
  have h := (full_turn_increment (V := deriv F) hT hF
    (continuousOn_const.mul hK) hD).2.2
  have h₀ : F 0 = X 0 := by simp [F,fluxCircle,T]
  have hend : F T = X T := by simp [F,fluxCircle]
  rw [h₀,hend] at h
  change ‖X T - X 0‖ ≤ ∫ t in Ioc 0 T, 6 * ‖X 0‖ * K t at h
  rw [integral_const_mul] at h
  exact h

end RemovableSingularityLean.StableRemoval

/-!
# Complete angular flow on a compact radial band

§7. On a compact part of the punctured surface, extend the normal
using local defining functions and a partition of unity. The extended
velocity remains tangent to every concentric sphere. A solution for a
local defining function stays on its zero set and has constant radius.
Uniqueness identifies this solution with the ambient flow on the band.
Closedness then gives invariance for all time.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Filter Topology Metric IntrinsicFlux OneSidedCurvature LocalGeometry RemovalCriteria
open scoped Manifold RealInnerProductSpace NNReal

variable {S K : Set E3} {N Y : E3 → E3}

/-- On a compact portion of the surface a continuous unit normal has a
compactly supported C¹ extension. -/
theorem full_turn_extend_normal (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hk : IsCompact K) (hks : K ⊆ S) :
    ∃ A : E3 → E3, ContDiff ℝ 1 A ∧ HasCompactSupport A ∧ EqOn A N K := by
  classical
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball (0 : E3)
  let P := fun y => if y ∈ K then {N y} else if y ∈ ball (0 : E3) R then univ else ({0} : Set E3)
  have hcP (y) : Convex ℝ (P y) := by
    unfold P
    split
    · exact convex_singleton _
    split
    · exact convex_univ
    exact convex_singleton _
  have hloc (x : E3) : ∃ U ∈ 𝓝 x, ∃ A : E3 → E3,
      ContMDiffOn 𝓘(ℝ,E3) 𝓘(ℝ,E3) 1 A U ∧ ∀ y ∈ U, A y ∈ P y := by
    by_cases hx : x ∈ K
    · obtain ⟨g,hg,he⟩ := flux_normal_chart hs (hks hx) (hc x (hks hx))
        (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
      have h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 (gapLocalNormal g) y ∧ gapLocalNormal g y ∈ P y := by
        filter_upwards [gap_local_normal_eventually hg, eventually_nhdsWithin_iff.mp he,
          isOpen_ball.mem_nhds (hR hx)] with y hy he' hy'
        refine ⟨hy.1,?_⟩
        by_cases hyK : y ∈ K
        · simpa only [P,ite_eq_left hyK,mem_singleton_iff] using (he' (hks hyK)).symm
        simp only [P,ite_eq_right hyK,ite_eq_left hy',mem_univ]
      obtain ⟨U,hu,hU⟩ := h.exists_mem
      exact ⟨U,hu,gapLocalNormal g,fun y hy =>
        (contMDiffAt_iff_contDiffAt.mpr (hU y hy).1).contMDiffWithinAt,
        fun y hy => (hU y hy).2⟩
    refine ⟨Kᶜ,hk.isClosed.isOpen_compl.mem_nhds hx,fun _ => 0,contMDiffOn_const,?_⟩
    intro y hy
    have h : y ∉ K := hy
    simp [P,h]
  obtain ⟨A,hA⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E3) hcP hloc
  refine ⟨A,contMDiff_iff_contDiff.mp A.contMDiff,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R)
    intro y hy
    by_contra hb
    have h : y ∉ ball (0 : E3) R := fun h => hb (ball_subset_closedBall h)
    have h' : y ∉ K := fun h' => h (hR h')
    exact hy (by simpa only [P,ite_eq_right h',ite_eq_right h,mem_singleton_iff] using hA y)
  intro y hy
  simpa only [P,ite_eq_left hy,mem_singleton_iff] using hA y

/-- Extend the angular field, preserving the radius along every ambient
trajectory. The extension is required to agree with the given normal
only on the specified compact set. -/
theorem full_turn_extend_velocity (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (hk : IsCompact K) (hks : K ⊆ S) :
    ∃ A : E3 → E3, EqOn A N K ∧ ContDiff ℝ 1 (fun y => tubeCross (A y) y) ∧
      HasCompactSupport (fun y => tubeCross (A y) y) := by
  obtain ⟨A,hA,hkA,hAN⟩ := full_turn_extend_normal hs hc hn hk hks
  refine ⟨A,hAN,(tubeCrossL.contDiff.comp hA).clm_apply contDiff_id,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact hkA
  intro y hy
  apply subset_tsupport
  intro he
  apply hy
  change tubeCrossL (A y) y = 0
  rw [he,map_zero]
  rfl

private theorem full_turn_constant {u : ℝ → ℝ} {a : ℝ}
    (hu : ∀ᶠ t in 𝓝 a, HasDerivAt u 0 t) : ∀ᶠ t in 𝓝 a, u t = u a := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hu
  rw [Real.ball_eq_Ioo] at h
  have ha : a ∈ Ioo (a-r) (a+r) := by constructor <;> linarith
  filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) ht ha

/-- Solve the angular equation on the surface near the prescribed time. -/
theorem full_turn_local {x : E3} (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y)) (hx : x ∈ S) (a : ℝ) :
    ∃ X : ℝ → E3, X a = x ∧ ∀ᶠ t in 𝓝 a, X t ∈ S ∧ ‖X t‖ = ‖x‖ ∧
      HasDerivAt X (tubeCross (N (X t)) (X t)) t := by
  obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx (hc x hx)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using hn y hy)
  let Z := fun y => tubeCross (gapLocalNormal g y) y
  have hZ : ContDiffAt ℝ 1 Z x :=
    (tubeCrossL.contDiff.contDiffAt.comp x
      (gap_local_normal_eventually hg).self_of_nhds.1).clm_apply contDiffAt_id
  obtain ⟨X,h0,ε,hε,hX⟩ := hZ.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ a
  have hd : ∀ᶠ t in 𝓝 a, HasDerivAt X (Z (X t)) t :=
    (isOpen_Ioo.eventually_mem (show a ∈ Ioo (a-ε) (a+ε) by constructor <;> linarith)).mono hX
  have ht : Tendsto X (𝓝 a) (𝓝 x) := by
    simpa only [h0] using hd.self_of_nhds.continuousAt.tendsto
  have hG : ∀ᶠ t in 𝓝 a, HasDerivAt (g ∘ X) 0 t := by
    filter_upwards [hd,ht.eventually (gap_local_normal_eventually hg)] with t hdt hgt
    have h := hgt.2.2.1.1.contDiffAt.differentiableAt (by norm_num)
    refine (h.hasFDerivAt.comp_hasDerivAt t hdt).congr_deriv ?_
    apply (hgt.2.2.2 (Z (X t))).mpr
    simp [Z, EuclideanSpace.inner_eq_star_dotProduct, tubeCross]
    rw [dotProduct_comm,dot_self_cross]
  have hQ : ∀ᶠ t in 𝓝 a, HasDerivAt (fun s => ⟪X s,X s⟫) 0 t := by
    filter_upwards [hd] with t hdt
    refine (hdt.inner ℝ hdt).congr_deriv ?_
    simp [Z, EuclideanSpace.inner_eq_star_dotProduct, tubeCross]
    rw [dotProduct_comm,dot_cross_self]
  refine ⟨X,h0,?_⟩
  filter_upwards [hd, full_turn_constant hG, full_turn_constant hQ, ht.eventually hg.2.2,
    ht.eventually (eventually_nhdsWithin_iff.mp he)] with t hdt hgt hqt hst hnt
  have hm : X t ∈ S := by
    apply hst.mpr
    rw [Function.comp_apply,Function.comp_apply,h0] at hgt
    exact hgt.trans (hg.2.2.self_of_nhds.mp hx)
  refine ⟨hm,?_,?_⟩
  · rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h0] at hqt
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hqt
  rw [hnt hm]
  exact hdt

/-- An ambient solution starting in a closed union of complete radial
levels remains there for all time. -/
theorem full_turn_invariant {L : ℝ≥0} {X : ℝ → E3} (hs : embedded_surface S)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (hk : IsClosed K) (hks : K ⊆ S)
    (hr : ∀ x ∈ K, ∀ y ∈ S, ‖y‖ = ‖x‖ → y ∈ K)
    (hl : LipschitzWith L Y) (he : EqOn Y (fun y => tubeCross (N y) y) K)
    (hX : ∀ t, HasDerivAt X (Y (X t)) t) (h0 : X 0 ∈ K) :
    ∀ t, X t ∈ K ∧ ‖X t‖ = ‖X 0‖ := by
  let D := {t | X t ∈ K ∧ ‖X t‖ = ‖X 0‖}
  have hcont : Continuous X := continuous_iff_continuousAt.mpr fun t => (hX t).continuousAt
  have hD : IsClopen D := by
    refine ⟨(hk.preimage hcont).inter (isClosed_eq hcont.norm continuous_const),isOpen_iff_mem_nhds.mpr ?_⟩
    intro a ha
    obtain ⟨Z,hZ,hz⟩ := full_turn_local hs hc hn (hks ha.1) a
    have hd : ∀ᶠ t in 𝓝 a, Z t ∈ K ∧ ‖Z t‖ = ‖X a‖ ∧ HasDerivAt Z (Y (Z t)) t := by
      filter_upwards [hz] with t ht
      have h := hr (X a) ha.1 (Z t) ht.1 ht.2.1
      exact ⟨h,ht.2.1,by rw [he h]; exact ht.2.2⟩
    have heq : Z =ᶠ[𝓝 a] X := ODE_solution_unique_of_eventually
      (v := fun _ => Y) (s := fun _ => univ) (Eventually.of_forall fun _ => hl.lipschitzOnWith)
      (hd.mono fun _ ht => ⟨ht.2.2,mem_univ _⟩)
      (Eventually.of_forall fun t => ⟨hX t,mem_univ _⟩) hZ
    filter_upwards [hd,heq] with t ht he'
    exact ⟨he' ▸ ht.1, he' ▸ ht.2.1.trans ha.2⟩
  intro t
  change t ∈ D
  rw [hD.eq_univ ⟨0,h0,rfl⟩]
  exact mem_univ t


/-- Flow of the spherical vector field for every time, including critical
points of the radius. The C¹ ambient realization can be used to change
variables on the surface. -/
theorem full_turn_compact_flow (hs : embedded_surface S) (hc : ContinuousOn N S)
    (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (hk : IsCompact K) (hks : K ⊆ S)
    (hr : ∀ x ∈ K, ∀ y ∈ S, ‖y‖ = ‖x‖ → y ∈ K) :
    ∃ Φ : ℝ → E3 → E3, Φ 0 = id ∧ ContDiff ℝ 1 (Function.uncurry Φ) ∧
      (∀ t, Function.LeftInverse (Φ (-t)) (Φ t)) ∧
      (∀ t s x, Φ (t+s) x = Φ t (Φ s x)) ∧
      ∀ x ∈ K, ∀ t, Φ t x ∈ K ∧ ‖Φ t x‖ = ‖x‖ ∧
        HasDerivAt (fun u => Φ u x) (tubeCross (N (Φ t x)) (Φ t x)) t ∧
        (tubeCross (N x) x = 0 → Φ t x = x) := by
  obtain ⟨A,hA,hY,hkY⟩ := full_turn_extend_velocity hs hc hn hk hks
  let Z := fun y => tubeCross (A y) y
  have he : EqOn Z (fun y => tubeCross (N y) y) K := fun y hy =>
    congrArg (fun m => tubeCross m y) (hA hy)
  obtain ⟨M,hM⟩ := (hkY.fderiv ℝ).exists_bound_of_continuous (hY.continuous_fderiv one_ne_zero)
  let L : ℝ≥0 := ⟨M,(norm_nonneg _).trans (hM 0)⟩
  have hl : LipschitzWith L Z := lipschitzWith_of_nnNorm_fderiv_le
    (hY.differentiable one_ne_zero) (fun x => hM x)
  obtain ⟨Φ,h₀,hΦ,hleft⟩ := exists_complete_compact_field_flow hY hkY
  have hd (x) (t) : HasDerivAt (fun u => Φ u x) (Z (Φ t x)) t :=
    hasDerivAt_iff_hasFDerivAt.mpr (hΦ x t).hasFDerivAt
  have h0 (x) : Φ 0 x = x := congrFun h₀ x
  have hu {f g : ℝ → E3} (hf : ∀ t, HasDerivAt f (Z (f t)) t)
      (hg : ∀ t, HasDerivAt g (Z (g t)) t) (h : f 0 = g 0) : f = g :=
    ODE_solution_unique_univ (v := fun _ => Z) (s := fun _ => univ)
      (fun _ => hl.lipschitzOnWith) (fun t => ⟨hf t,mem_univ _⟩)
      (fun t => ⟨hg t,mem_univ _⟩) h
  refine ⟨Φ,h₀,contDiff_iff_contDiffAt.mpr ?_,hleft,?_,?_⟩
  · intro p
    have hδ : 0 < |p.1| + 1 := by linarith only [abs_nonneg p.1]
    have h := contDiffOn_euclidean_flow hY hkY hδ h₀ (fun x t _ => hd x t)
    apply h.contDiffAt
    apply (isOpen_Ioo.prod isOpen_univ).mem_nhds
    exact ⟨abs_lt.mp (by linarith),mem_univ _⟩
  · intro t s x
    have h : (fun r => Φ (r+s) x) = fun r => Φ r (Φ s x) := by
      apply hu (fun r => (hd x (r+s)).comp_add_const r s) (hd _)
      simp only [zero_add,h0]
    exact congrFun h t
  intro x hx t
  have hx0 : Φ 0 x ∈ K := (h0 x).symm ▸ hx
  obtain ⟨hKt,hRt⟩ := full_turn_invariant hs hc hn hk.isClosed hks hr hl he (hd x) hx0 t
  refine ⟨hKt,hRt.trans (congrArg norm (h0 x)),?_,?_⟩
  · exact (hd x t).congr_deriv (he hKt)
  intro hz
  have hZx : Z x = 0 := (he hx).trans hz
  exact congrFun (hu (g := fun _ => x) (hd x)
    (fun s => by rw [hZx]; exact hasDerivAt_const s x) (h0 x)) t

end RemovableSingularityLean.StableRemoval
