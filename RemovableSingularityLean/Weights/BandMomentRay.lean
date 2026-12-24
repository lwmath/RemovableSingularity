/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentSigns
public import RemovableSingularityLean.Weights.BandRaise
import RemovableSingularityLean.Weights.BandSurfaceAE
import RemovableSingularityLean.IntrinsicFlux.FluxExteriorRays
import RemovableSingularityLean.IntrinsicFlux.FluxRadiusRayData
import RemovableSingularityLean.IntrinsicFlux.FluxGradient
import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import RemovableSingularityLean.IntrinsicFlux.FluxCoreBranch
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceSum
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the weight along selected exterior rays

§7. In annular units the fields Z and R
are the original logarithmic fields divided by the radial distance.
The extra terms in the derivative are the cutoff derivative and the
radial bias. The ray is chosen on the same cells as the flux test.
-/

public section

namespace RemovableSingularityLean.Weights

open Real NormedSpace IntrinsicFlux OneSidedCurvature LocalGeometry
open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology NNReal ContDiff

theorem band_moment_test_diff {S : Set E3} {u : E3 → ℝ} (hs : embedded_surface S)
    (hu : LocallyLipschitzOn S u) :
    ∀ᵐ x ∂(surfaceMeasure E3).restrict S, DifferentiableWithinAt ℝ u S x := by
  have hloc (x : S) : ∃ U : Set E3, IsOpen U ∧ x.val ∈ U ∧
      ∀ᵐ y ∂(surfaceMeasure E3).restrict (S ∩ U), DifferentiableWithinAt ℝ u S y := by
    obtain ⟨L,V,hV,hL⟩ := hu x.property
    obtain ⟨v,hv,he⟩ := hL.extend_real
    obtain ⟨O,ho,hx,hO⟩ := band_surface_ae hs x.property univ_mem hv.lipschitzOnWith
    obtain ⟨A,hA,hx',ha⟩ := mem_nhdsWithin.mp hV
    refine ⟨O ∩ A,ho.inter hA,⟨hx,hx'⟩,?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_right S inter_subset_left) hO,
      ae_restrict_mem ((measurableSet_gap_surface hs).inter (ho.inter hA).measurableSet)]
      with y hy hy'
    refine hy.congr_of_eventuallyEq_of_mem ?_ hy'.1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hy'.2.2),self_mem_nhdsWithin]
      with z hz hz'
    exact he (ha ⟨hz,hz'⟩)
  choose O ho hx h using hloc
  exact ae_restrict_of_open_cover ho (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩) h

private theorem band_moment_ray_product {S : Set E3} {x e : E3} {γ : ℝ → E3}
    {χ W s g : E3 → ℝ} (φ : ℝ → ℝ) (η t θ : ℝ) (hs : embedded_surface S)
    (hx : x ∈ S) (hx' : x ≠ 0) (hW : 0 < W x) (hγ : γ 0 = x)
    (hm : ∀ᶠ u in 𝓝 0, γ u ∈ S) (hd : HasDerivAt γ e 0)
    (ho : ⟪gapBaseNormal S x x,e⟫ = 0)
    (hs' : DifferentiableWithinAt ℝ s S x) (he : gapBaseGradient S s x = e) (hu : ‖e‖ = 1)
    (hχ : DifferentiableWithinAt ℝ χ S x) (hw : DifferentiableWithinAt ℝ W S x)
    (hg : DifferentiableWithinAt ℝ g S x) :
    let Q := fun y => χ y^2 * W y
    let ψ := bandPsi φ η t
    let f := fun y => χ y * √(W y * ψ (s y))
    let Z := ‖x‖⁻¹ • bandZ S W θ x
    let r := 2*χ x*W x*⟪gapBaseGradient S χ x,e⟫ + θ*Q x*⟪‖x‖⁻¹ • bandR S x,e⟫
    HasDerivAt (s ∘ γ) 1 0 ∧ HasDerivAt (Q ∘ γ) (Q x * ⟪Z,e⟫ + r) 0 ∧
    (∀ᶠ u in 𝓝 0, f (γ u)^2 = Q (γ u) * ψ (s (γ u))) ∧
    HasDerivAt (g ∘ γ) ⟪gapBaseGradient S g x,e⟫ 0 := by
  intro Q ψ f Z r
  have hp (u : E3 → ℝ) (h : DifferentiableWithinAt ℝ u S x) :
      HasDerivAt (u ∘ γ) ⟪gapBaseGradient S u x,e⟫ 0 := by
    rw [gapBaseGradient,gapTangentialGradient,normalize_eq_self_of_norm_eq_one
      (norm_gapBaseNormal hs hx),inner_sub_left,real_inner_smul_left,ho,mul_zero,
      sub_zero,inner_gradientWithin_left]
    rw [← hγ] at h ⊢
    exact h.hasFDerivWithinAt.comp_hasDerivAt 0 hd hm
  have hs₀ := hp s hs'
  rw [he,real_inner_self_eq_norm_sq,hu,one_pow] at hs₀
  have hw₀ := hp W hw
  have hw' : 0 < (W ∘ γ) 0 := by simpa only [Function.comp_apply,hγ] using hW
  have hpos : ∀ᶠ u in 𝓝 0, 0 < W (γ u) :=
    hw₀.continuousAt.eventually (lt_mem_nhds hw')
  refine ⟨hs₀,?_,?_,hp g hg⟩
  · have hlog := hp _ (hw.log hW.ne')
    have hder := (hw₀.log hw'.ne').unique hlog
    rw [Function.comp_apply,hγ] at hder
    have hder' := (div_eq_iff hW.ne').mp hder
    have hQ := ((hp χ hχ).mul (hp χ hχ)).mul hw₀
    simp only [Pi.mul_apply,Function.comp_apply,hγ,hder'] at hQ
    have hZ : Z = gapBaseGradient S (fun z => log (W z)) x -
        θ • (‖x‖⁻¹ • bandR S x) := by
      unfold Z bandZ
      rw [smul_sub,inv_smul_smul₀ (norm_ne_zero_iff.mpr hx'),smul_comm (‖x‖⁻¹) θ]
    rw [hZ,inner_sub_left,real_inner_smul_left]
    unfold Q r
    simp only [Q,sq,Function.comp_def]
    convert hQ using 1
    · funext y
      rfl
    ring
  filter_upwards [hpos] with u hu'
  have hψ : 0 < ψ (s (γ u)) := exp_pos _
  unfold f Q
  rw [mul_pow,sq_sqrt (mul_pos hu' hψ).le,mul_assoc]

theorem band_moment_rays
    {S V K₀ P : Set E3} {H d k : ℝ} {A : E3 → ℝ × ℝ → E3 × E3} {T₀ : E3 → ℝ → ℝ}
    (φ : ℝ → ℝ) (η t θ : ℝ) (χ W : E3 → ℝ) (hs : embedded_surface S)
    (hd : 0 < d) (hk : 0 < k) (hK : K₀ ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K₀ H d k P A T₀)
    (hχ : LocallyLipschitzOn S χ) (hw : LocallyLipschitzOn S W) :
    let Ω := fluxOmega S P d k
    let s := fluxRadius S P d k
    let e := fluxDirection S s
    let b := fun x => bandMomentSlope φ η t (s x)
    let Q := fun x => χ x^2 * W x
    let f := fun x => χ x * √(W x * bandPsi φ η t (s x))
    let g := fun x => f x * √(b x)
    let Z := fun x => ‖x‖⁻¹ • bandZ S W θ x
    let r := fun x => 2*χ x*W x*⟪gapBaseGradient S χ x,e x⟫ +
      θ*Q x*⟪‖x‖⁻¹ • bandR S x,e x⟫
    LocallyLipschitzOn S g →
    (∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) →
    (∀ x ∈ S, f x ≠ 0 → x ≠ 0) →
    ∀ᵐ x ∂(surfaceMeasure E3).restrict S, x ∈ Ω → f x ≠ 0 →
      ‖e x‖ = 1 ∧ ⟪gapBaseNormal S x x,e x⟫ = 0 ∧ 0 < s x ∧
      ∃ γ : ℝ → E3, γ 0 = x ∧ HasDerivAt (s ∘ γ) 1 0 ∧
      HasDerivAt (Q ∘ γ) (Q x * ⟪Z x,e x⟫ + r x) 0 ∧
      (∀ᶠ u in 𝓝 0, f (γ u)^2 = Q (γ u) * bandPsi φ η t (s (γ u))) ∧
      HasDerivAt (g ∘ γ) ⟪gapBaseGradient S g x,e x⟫ 0 := by
  intro Ω s e b Q f g Z r hg hbuf hx₀
  have hray := ae_imp_of_ae_restrict (flux_exterior_rays hs hd hk hsel)
  filter_upwards [ae_restrict_of_ae hray,band_moment_test_diff hs hχ,
    band_moment_test_diff hs hw,band_moment_test_diff hs hg] with x hr hχ' hw' hg'
  intro hx hn
  have hW : 0 < W x := by
    have hψ : 0 < bandPsi φ η t (s x) := exp_pos _
    by_contra! h
    exact hn (by unfold f; rw [sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h hψ.le),
      mul_zero])
  obtain ⟨p,hp,α,hα,u,hu,rfl⟩ :=
    hr hx ((closedBall_subset_closedBall (by linarith only [hd])).trans (hbuf x hx.1 hn))
  have hl := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp.1).1))
    (by norm_num : (0:ℝ) < 20)
  have ht : u ∈ Ioo 0 (T₀ p α) := ⟨hl.trans hu.1,hu.2⟩
  let y := (A p (u,α)).1
  obtain ⟨_,_,_,hs₀,_,hds,he,hu',htan⟩ := flux_radius_ray_data hs hd hk hK hsel hp hα ht
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinc := ((hfan p hp).2.2.2.2 α hα).2.2.2.1 u ht
  have hin : e y ∈ fluxIncoming S s y := Classical.epsilon_spec
    (show (fluxIncoming S s y).Nonempty from hinc.2.symm ▸ singleton_nonempty _)
  obtain ⟨γ,Y,hγ,hy,hgeo,_⟩ := hin
  obtain ⟨v,hv,hv'⟩ := exists_tangent_equation hs hx.1
  obtain ⟨_,hvn,_,hvo⟩ := (gap_local_normal_eventually hv).self_of_nhds
  rw [gap_tangentConeAt_eq hx.1 hv hvn (fun z => (hvo z).mp),SetLike.mem_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at htan
  have ho : ⟪gapBaseNormal S y y,e y⟫ = 0 := by rw [hv']; exact htan
  refine ⟨hu',ho,hs₀,γ,hγ,?_⟩
  exact band_moment_ray_product φ η t θ hs hx.1 (hx₀ y hx.1 hn) hW hγ
    (hgeo.mono fun _ h => h.1) (hy ▸ hgeo.self_of_nhds.2.2.1) ho hds he hu' hχ' hw' hg'

private theorem band_moment_energy_point {φ : ℝ → ℝ} {η : ℝ} {S : Set E3} {x : E3}
    {s f : E3 → ℝ} (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ)
    (hl : ∀ x, x ≤ -1 → φ x = 0) (hr : ∀ x, 0 ≤ x → φ x = 1)
    (hd : ∀ x, deriv φ x ≤ 2) (hη : 0 < η) (t : ℝ)
    (hs : embedded_surface S) (hx : x ∈ S) (hx₀ : 0 < ‖x‖)
    (hs₀ : 0 < s x) (hds : DifferentiableWithinAt ℝ s S x)
    (hu : ‖gapBaseGradient S s x‖ = 1) (hf : DifferentiableWithinAt ℝ f S x) :
    let b := fun y => bandMomentSlope φ η t (s y)
    let g := fun y => f y * √(b y)
    DifferentiableWithinAt ℝ g S x →
    fluxOrdinaryEnergy S g x ≤ 2*η*fluxOrdinaryEnergy S f x + 2*η^3*(f x/s x)^2 := by
  intro b g hg
  obtain ⟨hb,hb'⟩ := band_moment_slope hc hmon hl hr hη t (s x)
  have hb₀ : 0 < b x := (half_pos hη).trans_le hb
  let u := η^2/64 * deriv φ (η/32 * (log (s x) - log t))
  let v := u/(2*√(b x))
  obtain ⟨hder,hd₀,hd₁⟩ := band_moment_slope_deriv hc hmon hd η t (log (s x))
  have hv : v^2 ≤ η^3 := by
    unfold v
    rw [div_pow,mul_pow (2:ℝ) (√(b x)),sq_sqrt hb₀.le]
    apply (div_le_iff₀ (by positivity)).mpr
    change 0 ≤ u at hd₀
    change u ≤ η^2/32 at hd₁
    change η/2 ≤ b x at hb
    linarith only [pow_le_pow_left₀ hd₀ hd₁ 2,sq_nonneg (η^2),
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ η^3)]
  have he : HasDerivAt (bandMomentSlope φ η t) (u*(s x)⁻¹) (s x) := by
    refine (hder.comp _ (hasDerivAt_log hs₀.ne')).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hs₀] with z hz
    simp only [Function.comp_apply,exp_log hz]
  obtain ⟨p,hpx,_,hm,_,hdp⟩ := band_retract hs hx hx₀
  let G := fun U => gapBaseGradient S U x
  have hP (U : E3 → ℝ) (hU : DifferentiableWithinAt ℝ U S x) :
      HasFDerivAt (fun z => U (p z)) (innerSL ℝ (G U)) x := by
    have hh := band_pullback_proj hs hdp.differentiableAt hm (f := U)
      (by rwa [hpx]) (by rw [hpx,hdp.fderiv])
    rwa [hpx] at hh
  have he' : HasDerivAt (fun z => √(bandMomentSlope φ η t z)) (v/s x) (s x) := by
    rw [show v/s x = u*(s x)⁻¹/(2*√(b x)) by unfold v;ring]
    exact he.sqrt hb₀.ne'
  have hf' : HasFDerivAt (fun z => √(b (p z))) ((v/s x) • innerSL ℝ (G s)) x :=
    he'.comp_hasFDerivAt_of_eq x (hP s hds) (congrArg s hpx.symm)
  have hG : innerSL ℝ (G g) =
      (f x * (v/s x)) • innerSL ℝ (G s) + √(b x) • innerSL ℝ (G f) := by
    simpa only [hpx,smul_smul] using (hP g hg).unique ((hP f hf).mul hf')
  have hbound : ‖G g‖^2 ≤ 2*((f x*(v/s x))^2 + b x * ‖G f‖^2) := by
    rw [← innerSL_apply_norm ℝ (G g),hG]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      ((add_sq_le ..).trans_eq ?_)
    change ‖G s‖ = 1 at hu
    rw [norm_smul,norm_smul,innerSL_apply_norm,innerSL_apply_norm,hu,mul_one,
      Real.norm_eq_abs,sq_abs,mul_pow ‖√(b x)‖ ‖G f‖,Real.norm_eq_abs,sq_abs,sq_sqrt hb₀.le]
  have hstep : (f x*(v/s x))^2 ≤ η^3*(f x/s x)^2 := by
    rw [show f x*(v/s x) = v*(f x/s x) by ring,mul_pow]
    exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  let A := 1 + gapBaseCurvature S x ^ 2
  have hA : 0 ≤ A * f x^2 := by unfold A; positivity
  change b x ≤ η at hb'
  change ‖G g‖^2 + A*(f x*√(b x))^2 ≤ 2*η*(‖G f‖^2 + A*f x^2) + _
  rw [mul_pow,sq_sqrt hb₀.le]
  linarith only [hbound,hstep,mul_le_mul_of_nonneg_right hb' (sq_nonneg ‖G f‖),
    mul_le_mul_of_nonneg_right hb' hA,mul_nonneg hη.le hA]

/-- Control the energy of the second flux test on the whole surface.
The finite centers can be discarded. The short rays in the cores
give exactly the same unit gradient bound as the exterior rays. -/
theorem band_moment_energy {φ : ℝ → ℝ} {η : ℝ} {S V K₀ P : Set E3} {H d k : ℝ}
    {A : E3 → ℝ × ℝ → E3 × E3} {T₀ : E3 → ℝ → ℝ} {f : E3 → ℝ}
    (hc : ContDiff ℝ ∞ φ) (hmon : Monotone φ) (hl : ∀ x, x ≤ -1 → φ x = 0)
    (hr : ∀ x, 0 ≤ x → φ x = 1) (hd : ∀ x, deriv φ x ≤ 2) (hη : 0 < η) (t : ℝ)
    (hs : embedded_surface S) (hd' : 0 < d) (hk : 0 < k) (hK : K₀ ⊆ ball (0:E3) (1/4))
    (hsel : FluxTurnSelection S V K₀ H d k P A T₀) (hf : LocallyLipschitzOn S f)
    (hbuf : ∀ x ∈ S, f x ≠ 0 → closedBall x (30*d) ⊆ V) :
    let s := fluxRadius S P d k
    let b := fun y => bandMomentSlope φ η t (s y)
    let g := fun y => f y * √(b y)
    LocallyLipschitzOn S g →
    IntegrableOn (fluxOrdinaryEnergy S f) S (surfaceMeasure E3) →
    IntegrableOn (fluxOrdinaryEnergy S g) S (surfaceMeasure E3) →
      (∫ y in S, fluxOrdinaryEnergy S g y ∂surfaceMeasure E3) ≤
        2*η*(∫ y in S, fluxOrdinaryEnergy S f y ∂surfaceMeasure E3) +
        2*η^3*(∫ y in S, (f y/s y)^2 ∂surfaceMeasure E3) := by
  intro s b g hg h₀ h₁
  have hM := (flux_real_weights hs hsel hf (fun x hx hn =>
    (closedBall_subset_closedBall (by linarith only [hd'])).trans (hbuf x hx hn))).2.1
  have hP : surfaceMeasure E3 (insert 0 P) = 0 := by
    let _ := Measure.nullSingletonClass_hausdorff E3 (zero_lt_two : (0 : ℝ) < 2)
    rw [surfaceMeasure,smul_apply,(hsel.1.insert _).countable.measure_zero,smul_zero]
  have hray := ae_imp_of_ae_restrict (flux_exterior_rays hs hd' hk hsel)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h₀.const_mul _) (hM.const_mul _)]
  refine integral_mono_ae h₁ ((h₀.const_mul _).add (hM.const_mul _)) ?_
  filter_upwards [ae_restrict_of_ae hray,ae_restrict_mem (measurableSet_gap_surface hs),
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hP),
    band_moment_test_diff hs hf,band_moment_test_diff hs hg] with x h hx hn hf' hg'
  by_cases hm : closedBall x (13/4*d) ⊆ V
  · have hx₀ : x ≠ 0 := fun h' => hn (Or.inl h')
    have hxp : x ∉ P := fun h' => hn (Or.inr h')
    have hrep : ∃ p ∈ fluxContributing S P V d k, ∃ θ ∈ Ioc (-π) π,
        ∃ u ∈ Ioo 0 (T₀ p θ), (A p (u,θ)).1 = x := by
      by_cases ho : x ∈ fluxOmega S P d k
      · obtain ⟨p,hp,θ,hθ,u,hu,he⟩ := h ho hm
        have hl₀ := div_pos (mul_pos hk (cappedRadius_pos hs hd' (hsel.2.1 hp.1).1))
          (by norm_num : (0:ℝ) < 20)
        exact ⟨p,hp,θ,hθ,u,⟨hl₀.trans hu.1,hu.2⟩,he⟩
      obtain ⟨p,hp,θ,hθ,u,hu,he,_⟩ := flux_core_branch hs hd' hk hsel hx hm ho hxp
      exact ⟨p,hp,θ,hθ,u,hu,he⟩
    obtain ⟨p,hp,θ,hθ,u,hu,rfl⟩ := hrep
    obtain ⟨_,_,_,hs₀,_,hds,he,hu',_⟩ := flux_radius_ray_data hs hd' hk hK hsel hp hθ hu
    exact band_moment_energy_point hc hmon hl hr hd hη t hs hx (norm_pos_iff.mpr hx₀)
      hs₀ hds (he ▸ hu') hf' hg'
  have hz : g =ᶠ[𝓝[S] x] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hd')]
      with y hy hy'
    have hfy : f y = 0 := by
      by_contra hne
      apply hm
      intro z hz
      apply hbuf y hy hne
      rw [mem_closedBall]
      rw [mem_ball,dist_comm] at hy'
      linarith only [mem_closedBall.mp hz,hy',dist_triangle z x y,hd']
    exact mul_eq_zero_of_left hfy _
  have hgrad : gapBaseGradient S g x = 0 := by
    simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,hz.fderivWithin_eq_of_mem hx,
      fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]
  change fluxOrdinaryEnergy S g x ≤ 2*η*fluxOrdinaryEnergy S f x + 2*η^3*(f x/s x)^2
  unfold fluxOrdinaryEnergy
  rw [hgrad,hz.self_of_nhdsWithin hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  positivity

/-- After summation use 2H+2 and 2C for the common energy constants.
This is the third energy premise of `band_moment_signs_sum`. -/
theorem band_moment_energy_sum {η Q H C : ℝ} (hη : 0 < η) (hQ : 0 ≤ Q)
    (F : Finset ℕ) (M E₀ E₁ : ℕ → ℝ)
    (h : ∀ n ∈ F, E₁ n ≤ 2*η*E₀ n + 2*η^3*M n)
    (h₀ : (∑ n ∈ F, E₀ n) ≤ H*(Q + η^2*(∑ n ∈ F, M n)) + C) :
    (∑ n ∈ F, E₁ n) ≤ η*((2*H+2)*(Q + η^2*(∑ n ∈ F, M n)) + 2*C) := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h₀ hη.le,mul_nonneg hη.le hQ]

end RemovableSingularityLean.Weights
