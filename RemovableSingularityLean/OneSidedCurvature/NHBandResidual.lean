/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.NHSheetResidual
import RemovableSingularityLean.OneSidedCurvature.NHSheetOrientation
public import RemovableSingularityLean.OneSidedCurvature.MassAnnulusRadius
public import RemovableSingularityLean.OneSidedCurvature.TubeBandRegular
import RemovableSingularityLean.OneSidedCurvature.TubeFootDistance
import RemovableSingularityLean.OneSidedCurvature.TubeFootCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The relative Jacobi residual on the fixed band disk

§6. Shrink the common height threshold before
choosing the band. The change of cap along the base graph converts
the fixed graph scale to the relative radius at the point of evaluation.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open RemovableSingularityLean.OneSidedCurvature

open InnerProductSpace NormedSpace Bundle Set Metric Filter Manifold MeasureTheory RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => ball (0:Plane) (1 / 2)

private theorem nh_band_scale {T : Set E3} {c e : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : ℝ} (hT : embedded_surface T) (ha : 0 < a)
    (hscale : cappedRadius T (‖c‖ / 100) c = 16384*a)
    (hn : ‖e‖ = 1) (hu : tubeWallUnit T c e a i u) (hu0 : u 0 = 0)
    {x : Plane} (hx : x ∈ D) :
    let y := c + a • (i x + u x • e)
    0 < relativeCurvatureRadius T y ∧
      (‖y‖/a) * relativeCurvatureRadius T y ≤ 16387 := by
  intro y
  have hx' : x ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hx
  have hd : intrinsicEDist T y c ≤ ENNReal.ofReal (3*a) := by
    rw [intrinsicEDist_comm]
    have h := tube_foot_distance ha hn hu hx'
    simp only [map_zero,hu0,zero_smul,add_zero,smul_zero] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
      (by positivity) (mem_ball_zero_iff.mp hx').le))
  have hdist : dist y c ≤ 3*a := by
    have hh := (edist_le_intrinsicEDist T y c).trans hd
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
    exact hh
  have hnorm := (abs_norm_sub_norm_le y c).trans (show ‖y-c‖ ≤ 3*a by rwa [← dist_eq_norm])
  have hc := cappedRadius_le_cap (show 0 ≤ ‖c‖/100 by positivity) T c
  rw [hscale] at hc
  have hy : 0 < ‖y‖ := by linarith only [ha,hc,(abs_le.mp hnorm).1]
  have hy' : y ∈ T := (hu.2.2 x hx').1
  have hcap : cappedRadius T (‖y‖/100) y ≤ cappedRadius T (‖c‖/100) c + 3*a :=
    tube_foot_cap (by positivity) (by positivity) hd (by linarith only [ha,(abs_le.mp hnorm).2])
  rw [hscale] at hcap
  unfold relativeCurvatureRadius
  refine ⟨div_pos (cappedRadius_pos hT (by positivity) hy') hy,?_⟩
  rw [div_mul_div_comm,mul_comm a, mul_div_mul_left _ _ hy.ne',div_le_iff₀ ha]
  linarith only [hcap]

private theorem nh_band_error {r a d z ε : ℝ} (hd : 0 < d)
    (hs : r/a * d ≤ 16387) (hr : 0 ≤ r) (ha : 0 < a)
    (hz : 0 ≤ z) (he : z < ε / 16387^2) :
    (r/a)^2 * z ≤ ε / d^2 := by
  rw [le_div_iff₀ (by positivity : 0 < d^2),mul_right_comm,← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) hz).trans
    (by rw [mul_comm]; exact (lt_div_iff₀ (by norm_num : (0:ℝ) < 16387^2)).mp he |>.le)

/-- The physical contraction for the actual lift, uniformly over the
band. The normal can have either sign relative to the reference normal.
The weak equation, Hessian and contraction refer to the same H. -/
theorem tube_band_residual (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : ContMDiffOn I₃ I₃ ∞ φ φ.source) (hs : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) {U : Set E3}
    (hsub : k ⊆ U) (hu' : IsCompact U) (hco : Convex ℝ U) (hchart : U ⊆ φ.target)
    {p γ : ℝ} (hp : 1 < p) (hγ : γ ∈ Ioo (0:ℝ) 1) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ {a b δ : ℝ}, a < b → 0 < δ →
    ∀ {T Ω : Set E3}, (surfaceMeasure E3) (T ∩ k) < ⊤ → embedded_surface T → proper_in T Ω →
    stationary (fun y n => chartIntegrand φ G (y,n)) T Ω →
    stable (fun y n => chartIntegrand φ G (y,n)) T Ω →
    ∀ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    let M' := δ * M
    ∀ c ∈ T, let R := ‖c‖
    0 < R → -Real.log R ≤ 3 * M / 2 →
    let ρ := cappedRadius T (R / 100) c
    Real.exp (-a * M') / 20 ≤ ρ / R →
    closedBall c (R / 20) ⊆ Ω ∩ k →
    ∀ e : E3, e = gapBaseNormal T c c ∨ e = -gapBaseNormal T c c →
    ∀ t : ℝ, 0 < t → t ≤ C₀ * Real.sqrt (Real.exp (-a * M') * Real.exp (-b * M')) * R →
    c + t • e ∈ T →
    let s := ρ / 16384
    0 < s ∧ ∃ (i : Plane →ₗᵢ[ℝ] E3) (u v H : Plane → ℝ),
      ‖e‖ = 1 ∧ (∀ w, ⟪e,w⟫ = 0 ↔ ∃ z, i z = w) ∧
      tubeWallUnit T c e s i u ∧ tubeWallUnit T c e s i v ∧
      u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧ v 0 = t/s ∧ H 0 = t/s ∧
      (∀ z ∈ ball 0 1, ‖fderiv ℝ u z‖ ≤ 1 / 32 ∧ ‖fderiv ℝ v z‖ ≤ 1 / 12 ∧
        v z - u z ∈ Ioc (0:ℝ) (1 / 4)) ∧
      let X := fun x => i x + u x • e
      let N := nhGraphNormal i e u
      let Y := fun x => c + s • X x
      let L := fun x => Y x + (s * H x) • N x
      Y 0 = c ∧ L 0 = c + t • e ∧
      (∀ y : E3, intrinsicEDist T c y < ENNReal.ofReal (s/2) → y ∈ Y '' D) ∧
      (∀ y : E3, intrinsicEDist T (c+t • e) y < ENNReal.ofReal (s/8) → y ∈ L '' D) ∧
      InjOn L D ∧ (∀ x ∈ D, L x ∈ T ∧
        (N x = gapBaseNormal T (Y x) (Y x) ∨ N x = -gapBaseNormal T (Y x) (Y x)) ∧
        ∃ w ∈ ball 0 1, c + s • (i w + v w • e) = L x) ∧
      let J := chartScale (chartIntegrand φ G) c s
      nhHeightJacobi J X N H D C ∧
      (∀ x ∈ D, 0 < H x ∧ ContDiffAt ℝ 1 H x ∧ H 0 ≤ K*H x) ∧
      nhBound D γ (K * H 0) H ∧ nhBound D γ (K * H 0) (fderiv ℝ H) ∧
      ∃ W : Fin 2 → Fin 2 → Plane → ℝ,
        (∀ k j,
          let b := EuclideanSpace.basisFun (Fin 2) ℝ
          let μ := volume.restrict D
          MemLp (W k j) (ENNReal.ofReal p) μ ∧ lpNorm (W k j) (ENNReal.ofReal p) μ ≤ K * H 0 ∧
          ∀ ψ : Plane → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
            (∫ x in D, ψ x * W k j x) =
              -(∫ x in D, fderiv ℝ ψ x (b j) * fderiv ℝ H x (b k))) ∧
        let F := fun y w => chartIntegrand φ G (y,w)
        ∀ᵐ y ∂(surfaceMeasure E3).restrict (Y '' D),
          let Q := i.toContinuousLinearMap.adjoint
          let x := s⁻¹ • Q (y-c)
          let E := nhGraphFrame i e u
          let f := fun j => E j x
          let g := nhChartGradient Q E H x
          let ν := gapBaseNormal T y y
          let A := fun j => gapTangentialShape T (gapBaseNormal T y) y (f j)
          let Z := nhHessianColumn Q E x (fun j => ⟪g,f j⟫) (nhSlopePartial Q E H W x)
          x ∈ D ∧ Y x = y ∧ Orthonormal ℝ f ∧ (∀ j, ⟪ν,f j⟫ = 0) ∧
          |‖y‖^2 * joJacobi F (y,ν) f A (s*H x) g (s⁻¹ • Z) / (s*H x)| ≤
            ε / relativeCurvatureRadius T y ^ 2 ∧
          ∀ h : E3 → ℝ, DifferentiableAt ℝ h y → (∀ᶠ z in 𝓝 x, h (Y z) = s * H z) →
            let g' := svProj ν ((toDual ℝ E3).symm (fderiv ℝ h y))
            h y = s * H x ∧ g' = g ∧
            |‖y‖^2 * joJacobi F (y,ν) f A (h y) g' (s⁻¹ • Z) / h y| ≤
              ε / relativeCurvatureRadius T y ^ 2 := by
  obtain ⟨C,K,d,w₀,hC,hK,hd,_,hw,_,_,ht,htr⟩ :=
    tube_sheet_residual he hs hG hu' hco hchart hp hγ
  obtain ⟨_,_,_,_,hlift⟩ := tube_band_regular hN hW he hs hG hk (hsub.trans hchart) hp hγ
  refine ⟨C,K,hC,hK,?_⟩
  intro a b δ hab hδ T Ω hfin hT hpr hstat hstable C₀ ε hε
  obtain ⟨d',hd',hz⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (ht.eventually
    (eventually_lt_nhds (show 0 < ε / 16387^2 by positivity)))
  filter_upwards [hlift hab hδ hfin hT hpr hstat hstable C₀ (min d d') (lt_min hd hd')] with M hM
  intro M' c hc R hR hlog ρ hσ hball e he' t ht₀ ht' hmem s
  obtain ⟨i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hgap,_,_,_,hg,hH0,hy,hcore,_,_,_,
    hY,_,hcore',hall⟩ := hM c hc hR hlog hσ hball e he' t ht₀ ht' hmem
  have hpos : 0 < ρ := cappedRadius_pos hT (by positivity : 0 < R / 100) hc
  have hcap : ρ ≤ R / 100 := cappedRadius_le_cap (by positivity) T c
  have hone : ρ ≤ 1 := (cappedRadius_le_reciprocal hc _).trans
    (div_le_self zero_le_one (le_add_of_nonneg_right (gapBaseCurvature_nonneg T c)))
  have ha : 0 < ρ / 16384 := by positivity
  have heq : H 0 = v 0 := hH0.trans hv0.symm
  have hvb : v 0 ≤ d := by
    rw [← heq]
    obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := hall 0 (mem_ball_self (by norm_num))
    exact hh.trans (min_le_left _ _)
  have hball' : closedBall c (2*s) ⊆ Ω ∩ U := by
    have hsub' : closedBall c (2*s) ⊆ closedBall c (R / 20) :=
      closedBall_subset_closedBall (by unfold s; linarith only [hcap,hR])
    exact hsub'.trans (hball.trans (inter_subset_inter_right _ hsub))
  obtain ⟨hweak,hreg,hb,hb',W,hZ,hres⟩ := htr hT hpr hstat hstable ha (by linarith only [hone])
    hball' hn hi hu hv hu0 hvb hgap hd0 H heq (fun z hz' =>
      ⟨(hall z hz').1,(hall z hz').2.2.2.1⟩)
  refine ⟨ha,i,u,v,H,hn,hi,hu,hv,hu0,hd0,hv0,hH0,hgap,?_⟩
  intro X N Y L
  have hNormal : N = fun x => normalize (e - i (gradient u x)) := by
    funext x
    have hc' := (tube_fixed_components hn hi u x 1).2
    rw [one_mul,one_div] at hc'
    unfold N
    rw [nh_graph_normal,hc']
    rfl
  have hL : L = fun x => Y x + (s * H x) • normalize (e - i (gradient u x)) := by
    unfold L
    rw [hNormal]
  refine ⟨hg,by rw [hL]; exact hy,hcore,by rw [hL]; exact hcore',by rw [hL]; exact hY,?_,
    hweak,hreg,hb,hb',W,hZ,?_⟩
  · intro x hx
    obtain ⟨hP,_,_,_,hL',_,_,_,_,_,_,_,hor,hT'⟩ := hall x hx
    rw [hL,hNormal]
    exact ⟨hT',hor,_,hP,hL'.symm⟩
  intro F
  have hsmall : w₀ (H 0) < ε / 16387^2 := by
    obtain ⟨_,_,_,_,_,_,hpos₀,hh,_⟩ := hall 0 (mem_ball_self (by norm_num))
    exact hz ⟨hpos₀,hh.trans (min_le_right _ _)⟩
  filter_upwards [hres] with y hy'
  intro Q x E f g ν A Z
  obtain ⟨hx,hxy,hbound,hgrad⟩ := hy'
  have hx' : x ∈ ball (0:Plane) 1 := ball_subset_ball (by norm_num) hx
  have hs' : cappedRadius T (‖c‖ / 100) c = 16384*s := by
    change ρ = 16384 * (ρ/16384)
    ring
  obtain ⟨hd₁,hd₂⟩ := nh_band_scale hT ha hs' hn hu hu0 (x := x) hx
  change 0 < relativeCurvatureRadius T (Y x) at hd₁
  change (‖Y x‖ / s) * relativeCurvatureRadius T (Y x) ≤ 16387 at hd₂
  rw [show Y x = y from hxy] at hd₁ hd₂
  have hscale := nh_band_error hd₁ hd₂ (norm_nonneg y) ha (hw _) hsmall
  have hmem' : Y x ∈ U := by
    have hX := ((tube_fixed_section ha hn hi hu (by simp [hu0])
      (fun z hz' => (hgap z hz').1.trans (by norm_num))).1 x (ball_subset_ball (by norm_num) hx)).1.2
    have hn' : ‖X x‖ < 1 := mem_ball_zero_iff.mp hX
    apply (hball' _).2
    unfold Y
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le hn'.le).trans (by linarith)
  have hn' : N x ≠ 0 := norm_ne_zero_iff.mp
    ((nh_graph_unit hn (fun w => (hi _).mpr ⟨w,rfl⟩) u x).1.trans_ne one_ne_zero)
  let A' := fun j => fderiv ℝ N x (Q (f j))
  have href : Orthonormal ℝ f ∧ (∀ j, ⟪ν,f j⟫ = 0) ∧ svProj ν = svProj (N x) ∧
      ∀ t g Z', joJacobi F (y,ν) f A t g Z' = joJacobi F (y,N x) f (s⁻¹ • A') t g Z' := by
    unfold ν A
    rw [← show Y x = y from hxy]
    exact nh_sheet_reference (F := F) hT ha hn hi hu hx' (chartIntegrand_smul φ hG)
      (contDiffAt_chartIntegrand he hs hG (hchart hmem') hn')
  obtain ⟨hor,hperp,hproj,hjac⟩ := href
  have hest : |‖y‖^2 * joJacobi F (y,ν) f A (s*H x) g (s⁻¹ • Z) / (s*H x)| ≤
      ε / relativeCurvatureRadius T y ^ 2 := by
    rw [hjac]
    exact hbound.trans hscale
  refine ⟨hx,hxy,hor,hperp,hest,?_⟩
  intro h hh hh' g'
  obtain ⟨hval,hg'⟩ := hgrad h hh hh'
  have hgg : g' = g := by unfold g'; rw [hproj]; exact hg'
  refine ⟨hval,hgg,?_⟩
  rw [hgg,show h y = s * H x from hval]
  exact hest

end RemovableSingularityLean.OneSidedCurvature
