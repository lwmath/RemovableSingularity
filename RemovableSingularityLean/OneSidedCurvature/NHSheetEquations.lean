/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHNormalJacobi
public import RemovableSingularityLean.OneSidedCurvature.NHNormalTrace
public import RemovableSingularityLean.OneSidedCurvature.TubeSheetPair
public import RemovableSingularityLean.OneSidedCurvature.TubeFixedAgreement
public import RemovableSingularityLean.LocalGeometry.SVShape
import RemovableSingularityLean.OneSidedCurvature.TubeSideDilation
import Mathlib.Tactic.Linarith
import RemovableSingularityLean.LocalGeometry.JOJoint
import RemovableSingularityLean.LocalGeometry.JOFrame
import RemovableSingularityLean.OneSidedCurvature.TubeSymmetric
import RemovableSingularityLean.RemovalCriteria.RadialBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weak equation of the selected lift on a fixed disk

§2 and §6. Use the same height as in the band construction.
The two normalized sheets lie in a single stationary window. The
positive order fixes the sign of the normal in the weak equation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => ball (0:Plane) (1 / 2)

/-- Changing the height away from the test window leaves its weak
equation and both error fields unchanged on that window. -/
theorem nhHeightJacobi.congr {J : E3 × E3 → ℝ} {X n : Plane → E3}
    {h H : Plane → ℝ} {U : Set Plane} {C : ℝ} (hweak : nhHeightJacobi J X n h U C)
    (ho : IsOpen U) (heq : EqOn H h U) : nhHeightJacobi J X n H U C := by
  obtain ⟨j,A,hj,hb,hpair⟩ := hweak
  have hd : EqOn (fderiv ℝ H) (fderiv ℝ h) U := by
    intro x hx
    have he : H =ᶠ[𝓝 x] h := (ho.eventually_mem hx).mono fun _ hy => heq hy
    exact he.fderiv_eq
  refine ⟨j,A,hj,?_⟩
  intro R f w Z z
  have hw (x) (hx : x ∈ U) : w x = gapTestJet R h x := by
    simp only [w,gapTestJet,heq hx,hd hx]
  constructor
  · intro x hx
    unfold Z z
    rw [hw x hx,heq hx]
    exact hb x hx
  intro ψ hk hv P Y
  let P' := nhJacobiPair (Function.curry J) X n j (gapShape n j A) h ψ
  let Y' := fun x => -⟪nhErrorFlux (f x) (gapTestJet R h x),R x (fderiv ℝ ψ x)⟫ +
    nhErrorSource (f x) (gapTestJet R h x) * ψ x
  have hP : EqOn P P' U := by
    intro x hx
    simp only [P,P',nhJacobiPair,svGrad,heq hx,hd hx]
  have hY : EqOn Y Y' U := by
    intro x hx
    simp only [Y,Y',Z,z,hw x hx]
  rw [integrableOn_congr_fun hP ho.measurableSet,integrableOn_congr_fun hY ho.measurableSet,
    setIntegral_congr_fun ho.measurableSet hP,setIntegral_congr_fun ho.measurableSet hY]
  exact hpair ψ hk hv

/-- Identify the selected positive lift, including its first derivative,
on the open disk where both graph representations are valid. -/
theorem nh_tube_height_eq {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u v H t : Plane → ℝ} {a : ℝ} (hn : ‖e‖ = 1)
    (hi : ∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) (hv : tubeWallUnit T c e a i v)
    (hb : ∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4))
    (hH : ∀ x ∈ D,
      let s := H x / ‖e - i (gradient u x)‖
      x - s • gradient u x ∈ ball 0 1 ∧ v (x - s • gradient u x) = u x + s)
    (ht : nhCross u v t (1/2) (3/4)) :
    let h := fun x => |t x|
    EqOn H h D ∧ EqOn (fderiv ℝ H) (fderiv ℝ h) D := by
  intro h
  obtain ⟨heq,_⟩ := tube_fixed_agreement (H := H) (t := t) hn hi hv hb hH
    (fun x hx => ⟨ball_subset_ball (by norm_num) (ht x hx).2.1,(ht x hx).2.2.1⟩)
  have he : EqOn H h D := by
    intro x hx
    have hp := (ht x hx).2.2.2.2.2.1.mpr
      (sub_pos.mp (hb x (ball_subset_ball (by norm_num) hx)).2.2.1)
    exact (heq hx).trans (abs_of_pos hp).symm
  refine ⟨he,?_⟩
  intro x hx
  have he' : H =ᶠ[𝓝 x] h := (isOpen_ball.eventually_mem hx).mono fun _ hy => he hy
  exact he'.fderiv_eq

theorem nh_tube_scale (F : E3 × E3 → ℝ) (c : E3) (a : ℝ) :
    chartScale (chartScale F c (2*a)) 0 (1/2) = chartScale F c a := by
  funext p
  simp only [chartScale,zero_add,smul_smul,show 2*a*(1/2) = a by linarith]

theorem nh_tube_window {c : E3} {a : ℝ} (ha : 0 < a) {S : Set E3}
    (hball : closedBall c (2*a) ⊆ S) (y : E3) (hy : y ∈ B) :
    c + (2*a) • y ∈ S := by
  have ht := mul_pos zero_lt_two ha
  apply hball
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_of_le_one_right ht.le (mem_ball_zero_iff.mp hy).le

/-- The selected height has the weak Jacobi equation on the base disk.
The constants are independent of the two sheets and of their scale. -/
theorem tube_sheet_jacobi (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {T Ω : Set E3}, embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ {c e : E3} {i : Plane →ₗᵢ[ℝ] E3} {a : ℝ} {u v : Plane → ℝ},
    0 < a → 2 * a ≤ 1 → closedBall c (2 * a) ⊆ Ω ∩ k →
    ‖e‖ = 1 → (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) →
    tubeWallUnit T c e a i u → tubeWallUnit T c e a i v →
    u 0 = 0 → v 0 ≤ δ →
    (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
      v z - u z ∈ Ioc (0:ℝ) (1 / 4)) →
    fderiv ℝ u 0 = 0 →
    ∀ H : Plane → ℝ, H 0 = v 0 →
    (∀ x ∈ D,
      let s := H x / ‖e - i (gradient u x)‖
      x - s • gradient u x ∈ ball 0 1 ∧ v (x - s • gradient u x) = u x + s) →
    let X := fun x => i x + u x • e
    let N := nhGraphNormal i e u
    let J := chartScale (chartIntegrand φ G) c a
    nhHeightJacobi J X N H D C := by
  obtain ⟨_,_,hpair⟩ := tube_sheet_pair he hs hG hk hsub
  obtain ⟨l,hl,hscale⟩ := tube_fixed_chart he hs hG hk hsub
  obtain ⟨C,δ,hC,hδ,hweak⟩ := nh_weak_height_jacobi hl (inv_pos.mpr hl)
    (by norm_num : (0:ℝ) < 1 / 2) (by norm_num : (1:ℝ) / 2 < 3 / 4) (by norm_num)
    (by norm_num : (0:ℝ) < 1 / 10) le_rfl
  refine ⟨C,min (1/16) δ,hC,lt_min (by norm_num) hδ,?_⟩
  intro T Ω hT hpr hstat hstable c e i a u v ha ha' hball hn hi hu hv hu0 hv0 hb hd0 H _ hH X N J
  obtain ⟨hv₁,hv₂⟩ := le_min_iff.mp hv0
  obtain ⟨_,_,_,_,h₁,h₂,hlt⟩ :=
    hpair hT hpr hstat hstable ha ha' hball hn hi hu hv hu0 hv₁ hb
  have hv' : 0 < v 0 := by
    simpa only [hu0] using hlt 0 (mem_ball_self zero_lt_one)
  have hmem := nh_tube_window ha hball
  obtain ⟨hlow,_,hf,hd,hell⟩ := hscale c (2*a) ⟨mul_pos zero_lt_two ha,ha'⟩
    (fun y hy => (hmem y hy).2)
  have hstat' := tube_side_dilation (c := c) hT hpr hstat hstable ha
    (isOpen_ball (x := (0:E3)) (ε := 1)) (by
      rintro _ ⟨y,hy,rfl⟩
      apply (hball _).1
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le]
      exact (mul_le_of_le_one_right ha.le (mem_ball_zero_iff.mp hy).le).trans (by linarith))
  let S := ((fun y : E3 => c + a • y) ⁻¹' T) ∩ B
  have hX : MapsTo X D S := fun x hx =>
    ((tube_fixed_section ha hn hi hu (by simp [hu0])
      (fun z hz => (hb z hz).1.trans (by norm_num))).1 x (ball_subset_ball (by norm_num) hx)).1
  let Y := fun x => i x + v x • e
  have hY : MapsTo Y (ball 0 (3/4)) S := fun x hx =>
    ((tube_fixed_section ha hn hi hv (by rwa [abs_of_pos hv'])
      (fun z hz => (hb z hz).2.1)).1 x (ball_subset_ball (by norm_num) hx)).1
  have hmargin (x) (hx : x ∈ D) :
      closedBall (X x) (1/10) ⊆ (fun y : E3 => 0 + (1/2:ℝ) • y) ⁻¹' B := by
    intro y hy
    have hx' := mem_ball_zero_iff.mp (hX hx).2
    have hy' := (dist_triangle y (X x) 0).trans
      (add_le_add (mem_closedBall.mp hy) le_rfl)
    rw [dist_zero_right,dist_zero_right] at hy'
    rw [mem_preimage,zero_add,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num :
      (0:ℝ) ≤ 1/2)]
    linarith only [hx',hy']
  have hJ : stationary (fun y z => chartScale (chartScale (chartIntegrand φ G) c (2*a))
      0 (1/2) (y,z)) S B := by
    rw [nh_tube_scale]
    exact hstat'.2.2.1
  obtain ⟨t,s,ht₀,ht,_,hsign,hjac⟩ := hweak (fun y w => chartIntegrand φ G (c+(2*a) • y,w))
    hlow (fun y => chartIntegrand_smul φ hG _) hf hd hell 0 e (1/2) i u v (by norm_num)
    (by norm_num) hn (fun z => (hi _).mpr ⟨z,rfl⟩) h₁ h₂ (Or.inl hlt) (v 0)
    (by simp [hd0,graphNormalHorizontal])
    (by simp [hd0,hu0,graphNormalHorizontal,graphNormalVertical]) (by rwa [abs_of_pos hv'])
    S S B B hstat'.1 hJ hJ hX hY (fun _ hx => isOpen_ball.mem_nhds (hX hx).2)
    (fun _ hx => isOpen_ball.mem_nhds (hY hx).2) hmargin
  have hs₀ := hsign 0 (mem_ball_self (by norm_num))
  rw [ht₀,abs_of_pos hv'] at hs₀
  have hs' : s = 1 := mul_right_cancel₀ hv'.ne' (hs₀.symm.trans (one_mul _).symm)
  subst s
  change nhHeightJacobi (chartScale (chartScale (chartIntegrand φ G) c (2*a)) 0 (1/2))
    X (fun x => (1:ℝ) • N x) (fun x => |t x|) D C at hjac
  simp only [nh_tube_scale,one_smul] at hjac
  exact hjac.congr isOpen_ball (nh_tube_height_eq (H := H) hn hi hv hb hH ht).1

end RemovableSingularityLean.OneSidedCurvature

/-!
## Changing units in the Jacobi trace

§2 and §6. The tangent gradient is unchanged when
both the position and the height are multiplied by a. The shape and
the covariant derivative of the gradient gain the factor a⁻¹.
-/

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature
open Set Filter Topology Metric InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {F : E3 → E3 → ℝ} {a : ℝ} {c x n : E3}

/-- Horizontal derivatives gain one factor of the scale. -/
private theorem nh_coeff_scale (hf : ContDiffAt ℝ 3 (Function.uncurry F) (c+a • x,n)) :
    let G := fun y w => F (c+a • y) w
    joP G (x,n) = joP F (c+a • x,n) ∧
    (∀ v w : E3, D (joP G) (x,n) (v,a • w) = a • D (joP F) (c+a • x,n) (v,w)) ∧
    (∀ v : E3, D (joH G) (x,n) (v,0) = a * (a * D (joH F) (c+a • x,n) (v,0))) := by
  intro G
  let L := fun p : E3 × E3 => (c+a • p.1,p.2)
  have hL : HasFDerivAt L (chartScaleLinear a) (x,n) := by
    have h := ((chartScaleLinear a).hasFDerivAt (x := (x,n))).const_add (c,(0:E3))
    simpa only [Prod.mk_add_mk,chartScaleLinear_apply,zero_add,L] using h
  have hp := (joP_diff hf).hasFDerivAt.comp (x,n) hL
  have hh := ((joH_diff hf).hasFDerivAt.comp (x,n) hL).const_smul a
  have hH : joH G = a • (joH F ∘ L) := by
    funext p
    change mixedNormalTrace (fun y => F (c+a • y)) p.1 p.2 =
      a * mixedNormalTrace F (c+a • p.1) p.2
    rw [mixedNormalTrace_dilate (G := fun y => F (c+y))]
    simp only [mixedNormalTrace,fderiv_comp_add_left (f := fun z => gradient (F z) p.2)]
  refine ⟨rfl,?_,?_⟩
  · intro v w
    change D (joP F ∘ L) (x,n) (v,a • w) = _
    rw [hp.fderiv,ContinuousLinearMap.comp_apply,chartScaleLinear_apply]
    exact map_smul (D (joP F) (c+a • x,n)) a (v,w)
  · intro v
    rw [hH,hh.fderiv,smul_apply,ContinuousLinearMap.comp_apply,
      chartScaleLinear_apply,smul_eq_mul]
    have he : (a • v,(0:E3)) = a • (v,(0:E3)) := by simp
    rw [he,map_smul,smul_eq_mul]

/-- Covariance of the Jacobi operator, with the height in physical
units on the right and in graph units on the left. -/
theorem nh_jacobi_scale (hf : ContDiffAt ℝ 3 (Function.uncurry F) (c+a • x,n))
    (e A : Fin 2 → E3) (t : ℝ) (g : E3) (B : Fin 2 → E3) :
    let G := fun y w => F (c+a • y) w
    joJacobi G (x,n) e (a • A) t g (a • B) =
      a * joJacobi F (c+a • x,n) e A (a*t) g B := by
  intro G
  obtain ⟨hp,hd,hh⟩ := nh_coeff_scale hf
  have hd' (v : E3) : D (joP G) (x,n) (v,0) = a • D (joP F) (c+a • x,n) (v,0) := by
    simpa only [smul_zero,G] using hd v 0
  have hdiv : joDiv G (x,n) e (a • A) g (a • B) =
      a * joDiv F (c+a • x,n) e A g B := by
    simp only [G,joDiv,Pi.smul_apply,hp,hd,map_smul,smul_apply,
      smul_eq_mul,mul_add,Finset.mul_sum]
  have hQ : joQ G (x,n) e (a • A) = a * (a * joQ F (c+a • x,n) e A) := by
    dsimp only [joQ,joR,Pi.smul_apply]
    simp only [hd',G,hp,hh,map_smul,smul_apply,smul_eq_mul,
      mul_add,mul_sub,mul_neg,Finset.mul_sum]
  rw [joJacobi,joJacobi,hdiv,hQ]
  ring

theorem nh_height_rescale (ha : 0 < a) (hf : ContDiffAt ℝ 3 (Function.uncurry F) (c+a • x,n))
    (e A : Fin 2 → E3) (t : ℝ) (g : E3) (B : Fin 2 → E3) :
    let y := c+a • x
    let G := fun y w => F (c+a • y) w
    ‖y‖^2 * joJacobi F (y,n) e (a⁻¹ • A) (a*t) g (a⁻¹ • B) / (a*t) =
      (‖y‖ / a)^2 * (joJacobi G (x,n) e A t g B / t) := by
  intro y G
  have h := nh_jacobi_scale hf e (a⁻¹ • A) t g (a⁻¹ • B)
  rw [smul_inv_smul₀ ha.ne',smul_inv_smul₀ ha.ne'] at h
  have h' : joJacobi G (x,n) e A t g B =
      a * joJacobi F (y,n) e (a⁻¹ • A) (a*t) g (a⁻¹ • B) := h
  rw [h']
  by_cases ht : t = 0
  · simp [ht]
  field_simp

variable {i : Plane →ₗᵢ[ℝ] E3} {u H : Plane → ℝ} {r : Plane} {h : E3 → ℝ}

/-- The trace depends on an ambient extension of the height only
through its restriction to the physical graph. -/
theorem nh_sheet_tangent (ha : 0 < a) (hn : ‖n‖ = 1) (hi : ∀ w, ⟪n,i w⟫ = 0)
    (hu : ContDiffAt ℝ 2 u r) (hH : ContDiffAt ℝ 1 H r) :
    let X := fun z => i z + u z • n
    let Y := fun z => c + a • X z
    let N := nhGraphNormal i n u
    let E := nhGraphFrame i n u
    let Q := i.toContinuousLinearMap.adjoint
    DifferentiableAt ℝ h (Y r) → (∀ᶠ z in 𝓝 r, h (Y z) = a * H z) →
    svProj (N r) ((toDual ℝ E3).symm (D h (Y r))) = nhChartGradient Q E H r := by
  intro X Y N E Q hh he
  have hX : DifferentiableAt ℝ X r := (nh_graph_diff hn hi hu).1.differentiableAt (by decide)
  have hY : HasFDerivAt Y (a • D X r) r := (hX.hasFDerivAt.const_smul a).const_add c
  have hD := ((hh.hasFDerivAt.comp r hY).congr_of_eventuallyEq
    (show (fun z => a • H z) =ᶠ[𝓝 r] h ∘ Y from he.mono (fun _ hz => hz.symm))).unique
    ((hH.differentiableAt one_ne_zero).hasFDerivAt.const_smul a)
  obtain ⟨hf,ht⟩ := nh_graph_frame_tangent hn hi u r
  let g := (toDual ℝ E3).symm (D h (Y r))
  have hN := (nh_graph_unit hn hi u r).1
  have heq : (∑ j, ⟪svProj (N r) g,E j r⟫ • E j r) = svProj (N r) g :=
    jo_tangent_expansion hN hf ht (tube_proj_tangent hN g)
  refine heq.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have hv := DFunLike.congr_fun hD (Q (E j r))
  change D h (Y r) (a • D X r (Q (E j r))) = a * D H r (Q (E j r)) at hv
  have hq : D X r (Q (E j r)) = E j r := nh_graph_tangent_inverse hn hi hu (ht j)
  rw [hq,map_smul,smul_eq_mul] at hv
  have ht' : svProj (N r) (E j r) = E j r := by
    change E j r - ⟪N r,E j r⟫ • N r = E j r
    rw [show ⟪N r,E j r⟫ = 0 from ht j,zero_smul,sub_zero]
  rw [tube_proj_inner,ht']
  change ⟪gradient h (Y r),E j r⟫ • E j r = _
  rw [inner_gradient_left,mul_left_cancel₀ ha.ne' hv]

end RemovableSingularityLean.OneSidedCurvature
