/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentRareCore
public import RemovableSingularityLean.Weights.BandMomentZPoint
public import RemovableSingularityLean.Weights.BandMomentZMeasure
public import RemovableSingularityLean.Weights.BandMomentZNorm
public import RemovableSingularityLean.Weights.BandMomentZWindow
public import RemovableSingularityLean.Weights.BandCubeGeometry
import RemovableSingularityLean.Weights.BandMomentCutoff
import RemovableSingularityLean.IntrinsicFlux.FluxRealWeights
import RemovableSingularityLean.LocalGeometry.JOEstimates
import RemovableSingularityLean.LocalGeometry.TangentNormal
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.Weights.BandSwitchTensor
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The norm recurrence on the current core

§7. All preceding fields use the same cutoff, the same
measure and one error budget. The measurable outputs are the ones
in the global weak equation. The only moments in the hypotheses
come from earlier steps.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory InnerProductSpace IntrinsicFlux
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- The tensor bound for the common norm and the initial cost is fixed
on the chart before choosing any exponent. -/
theorem band_moment_z_tensor (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target) :
    let F := fun y n => chartIntegrand φ G (y,n)
    ∃ L : ℝ, 0 < L ∧ ∀ {S : Set E3}, embedded_surface S → proper_in S P₀ →
      ∀ x ∈ S, let ν := gapBaseNormal S x x
      ‖joP F (x,ν)‖ ≤ L ∧ ∀ w, ⟪ν,w⟫ = 0 → 0 ≤ joP F (x,ν) w w := by
  intro F
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨m,L,hm,hL,hb⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  refine ⟨L,hL,?_⟩
  intro S hs hp x hx ν
  have hu := ball_subset_closedBall (hp.1 hx).1
  have hn := norm_gapBaseNormal hs hx
  obtain ⟨_,⟨_,h₂,_⟩,hell⟩ := hb x hu ν hn
  have hg : ContDiffAt ℝ 3 (Function.uncurry F) (x,ν) :=
    contDiffAt_chartIntegrand hc hi hG (htarget hu) (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ hL.le fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
    rw [Real.norm_eq_abs]
    exact joP_bound hg h₂ a b
  intro w hw
  exact (mul_nonneg hm.le (sq_nonneg ‖w‖)).trans ((hell w hw).trans_eq
    (chart_vertical_hessian (hg.of_le (by decide)) w w).symm)

theorem band_moment_z_count (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (heven : Function.Even k) {A ϑ : ℝ} (hA : 0 ≤ A)
    (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1) {η ζ A₀ v L₀ : ℝ} (hη : η ∈ Ioo (0:ℝ) 1)
    (hζ : 0 < ζ) (hA₀ : 0 < A₀) (hv : 0 < v) (hL₀ : 0 ≤ L₀) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let D := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    ∃ J₀ : ℝ, 1 ≤ J₀ ∧ ∀ J ≥ J₀,
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1/6 ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
    ∀ {α K₁ C' H' ε : ℝ}, 0 < α → α ≤ 1 → 0 ≤ K₁ → 1 ≤ C' → 8 ≤ H' →
    c < (1/1000)*η/8 → ∀ {δ : ℕ → ℝ}, (∀ l, 0 < δ l) →
    (∀ l : ℕ, 1 ≤ l → δ (l+1)/δ l ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) →
    ∀ {j N : ℕ}, j < N → (∀ l < j+1, bandExponent α c l ∈ Icc (ϑ/2) 1) →
    ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → Monotone f → (∀ z, z ≤ -1 → f z = 0) →
    (∀ z, 0 ≤ z → f z = 1) →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0:ℝ) τ₀, ∀ᶠ M : ℝ in atTop,
    let U := bandIterate S α ε M δ k J c
    let θ := bandExponent α c
    let Φ := fun l => countPhi S (U l) k (θ l) (δ (l+1)*M) J
    let Z := fun l => bandZ S (U l) (θ l)
    let V := countCore S M δ (j+1)
    let t := bandCutoff (δ (j+1+1)*M)/1000
    let ψ := bandPsi f η t
    0 < initialMass S α ε M →
    (∀ l < j+1, 0 < countNormalizer (countCore S M δ (l+1)) (U l) (Φ l) c) →
    (∀ l ≤ j+1, (∀ x ∈ countDomain S M δ l, 0 < U l x) ∧
      bandRegular E3 S (countDomain S M δ l) (U l)) →
    (∀ l ≤ j+1, ∀ x ∈ countDomain S M δ l, D x * ‖Z l x‖ ≤ A) →
    (∀ l ≤ j, IntegrableOn (bandMomentDensity S (U l) f η M δ l)
        (countInterior S M δ l) radialMeasure ∧
      (∫ x in countInterior S M δ l, bandMomentDensity S (U l) f η M δ l x ∂radialMeasure) ≤ K₁) →
    (∀ l < j+1, bandStepCosts S M δ l (initialWeight S α ε M) (U l) k α J c f η C' H' τ) →
    IntegrableOn (U (j+1)) V radialMeasure →
    (∀ x ∈ V, ‖P x‖ ≤ L₀ ∧ ∀ w, ⟪ν x,w⟫ = 0 → 0 ≤ P x w w) →
    ∀ χ : E3 → ℝ, ContinuousOn χ V → (∀ x ∈ V, |χ x| ≤ 1) →
    (∀ x ∈ countInterior S M δ (j+1), χ x = 1) →
    ∀ {B : Finset ℕ} {u s : ℕ → E3 → ℝ} {R : ℕ → ℝ},
    let w := fun x => χ x^2*U (j+1) x*ψ (D x)
    let X := fun l x => w x*⟪fluxIntrinsicTensor F S x (Z l x),Z l x⟫
    let r := fun l => √(∫ x in V, X l x ∂radialMeasure)
    let G' := fun n => bandAnnularMomentDensity (U (j+1)) (u n) (s n) f η t (R n)
    let m := ∑ n ∈ B, ∫ x in V, G' n x ∂radialMeasure
    (∀ x ∈ V, χ x^2 = ∑ n ∈ B, u n x^2) →
    (∀ x ∈ V, ∀ n ∈ B, u n x ≠ 0 → 0 < s n x ∧
      s n x ≤ A₀*(‖x‖/R n)*D x ∧ |log (D x)-log (s n x)| ≤ A₀) →
    (∀ n ∈ B, IntegrableOn (G' n) V radialMeasure) →
    (∀ l ≤ j+1, IntegrableOn (X l) V radialMeasure) ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (N*c*ρ)^2 ≤ v*η^2*m + 1 ∧
    ∀ i < j+1, ∀ (H Y₀ : E3 → E3) (mixed square : E3 → ℝ),
    let I := countDomain S M δ (i+1)
    let T := bandLength (δ (i+1)*M)
    let g := scaledKernel k (δ (i+1)*M) J
    Measurable H → Measurable mixed →
    (∀ x ∈ I, ∀ p n s a, bandFrame S M δ i x p n s a →
      let w := bandMass (U i) x (n x)
      let V := fun y => Z i (bandPoint x (n x) y)
      let Y := fun y => bandRaise x (bandHeightForm p a x y)
      let Q := fun y => (toDual ℝ E3).symm (P x (Y y))
      let b := fun y => a y x
      let m := fun y => bandMass (U i) (p x) (n x) (b y)
      let Z' := fun y => svProj (ν x) (Z i (bandHit p n a y x))
      H x = svProj (ν x) (interiorAverage s w g (θ i) T V 0) ∧
      mixed x = edgeAverage s w g (θ i) T (fun _ _ => Q) V 0 ∧
      H x = (∫ u, bandH g (θ i) s b m T Z' u ∂biasMeasure) ∧
      Y₀ x = (∫ u, bandA g (θ i) s 0 b m T Y u ∂biasMeasure) ∧
      square x = (∫ u, bandA g (θ i) s 0 b m T (fun y => P x (Y y) (Y y)) u ∂biasMeasure)) →
    let G₀ := fun n x => u n x^2 * U (j+1) x * ψ (s n x) * square x
    ∀ {Q : ℝ}, 0 ≤ Q → (∀ n ∈ B, IntegrableOn (G₀ n) V radialMeasure) →
    (∑ n ∈ B, ∫ x in V, G₀ n x ∂radialMeasure) ≤ Q →
      r (i+1) ≤ (1+c*ζ)*r i + c*θ i * (exp (A₀*η) * √Q) + c*ρ := by
  intro F D ν P
  obtain ⟨_,_,hgeo⟩ :=
    band_cube_geometry hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
      hk hsup hk₀ hone heven hA hϑ hϑ'
  obtain ⟨J₀,hJ₀,hline⟩ := hgeo hζ
  refine ⟨J₀,hJ₀,?_⟩
  intro J hJ
  have hj' := zero_lt_one.trans_le (hJ₀.trans hJ)
  obtain ⟨c₀,hc₀,hc₁,hop⟩ := hline J hJ
  refine ⟨c₀,hc₀,hc₁,?_⟩
  intro c hc α K₁ C' H' ε hα hα' hK₁ hC' hH' hcη δ hd hstep j N hj hθ f hf hm hl hu
  obtain ⟨e,he₀,hbudget⟩ := band_moment_z_budget (c := c) N hA₀ hη.1 hv hL₀
  choose a ha hh using fun i : Fin (j+1) => hop c hc (ε := ε) hα hα' hK₁
    (le_refl 1) hη hcη hd hstep (Nat.le_of_lt_succ i.isLt) hθ hf hm hl hu e he₀
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hg := (Finset.eventually_all Finset.univ).mpr fun i _ => hh i
  refine ⟨min (a z) (1/6),lt_min (ha z) (by norm_num),?_⟩
  intro τ hτ
  have hτ' (i) := (hτ.2.trans (min_le_left _ _)).trans (hz i (Finset.mem_univ _))
  have hτ'' : 3*τ ≤ 1/2 := by linarith only [hτ.2.trans (min_le_right _ _)]
  have hδ (l) (hl' : 1 ≤ l) := (hstep l hl').trans (min_le_left _ _)
  have h := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  have hrare := band_moment_rare_core (j := j) hs hp h hd hδ ⟨hα,hα'⟩
    ⟨hc.1.le,hc.2.trans hc₁⟩ ⟨hη.1,hη.2.le⟩ hC' hτ'' hA J zero_lt_one (sq_pos_of_pos he₀)
  filter_upwards [hg,band_moment_z_point hs hp h hd hδ N hA he₀ hk.continuous hsup hk₀ hone hj',
    hrare,eventually_ge_atTop (0:ℝ)] with M hg' hpt hr hM
  intro U θ Φ Z V t ψ hmass hnorm hreg hgrad hmoment hcost hwi hjet χ hχ hχ' hχ₁ B u s R
    w X r G' m hpart hscale hi
  let T₀ := fun x => χ x^2 * bandMomentDensity S (U (j+1)) f η M δ (j+1) x
  let b₀ := ∫ x in V, T₀ x ∂radialMeasure
  have hV := count_core_measurable hs hp M δ (j+1)
  have hsub' (l) (hl : l ≤ j+1) : V ⊆ countDomain S M δ l := by
    intro x hx
    cases l with
    | zero =>
      refine ⟨⟨hx.1.1,?_⟩,Or.inl rfl⟩
      simpa only [countBand,Nat.cast_zero,mul_zero,neg_zero] using count_band_subset M (j+1) hx.1.2
    | succ i =>
      exact (band_rare_nesting hd hδ hM hl hx.1 (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
  obtain ⟨hw,hw'⟩ := hreg (j+1) le_rfl
  have hw₀ (x) (hx : x ∈ V) := hw x (count_core_subset S M δ (j+1) hx)
  have hw₁ (x) (hx : x ∈ V) : 0 ≤ w x :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hw₀ x hx).le) (exp_pos _).le
  have hT : IntegrableOn T₀ V radialMeasure :=
    (band_moment_cutoff hs hp hf hm hl hu hη.1 (Nat.succ_pos j)
      (mul_nonneg (hd _).le hM) hw hwi hχ (fun x hx => by
        rw [← sq_abs];exact pow_le_one₀ (abs_nonneg _) (hχ' x hx)) hχ₁).1
  have hTe (x) : T₀ x = w x * D x^(-2:ℝ) := by
    change χ x^2 * (U (j+1) x * D x^(-2:ℝ) * ψ (D x)) = _
    unfold w
    ring
  have hT₀ (x) (hx : x ∈ V) : 0 ≤ T₀ x := by
    rw [hTe]
    exact mul_nonneg (hw₁ x hx) (rpow_nonneg (div_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) _)
  have hb₀ : 0 ≤ b₀ := setIntegral_nonneg hV hT₀
  have hcomp : b₀ ≤ A₀^2*exp (η*A₀)*m :=
    band_moment_comparison hf hm hl hu hη.1 (Nat.succ_pos j) hV hw₀ hpart hscale hT hi
  have hmem : 0 ≤ m := nonneg_of_mul_nonneg_right (hb₀.trans hcomp) (by positivity)
  have hP := (band_cube_continuous (g := fun _ => 1) he hG htarget hs hp
    (fun _ _ _ _ _ _ => ⟨contDiffAt_const,rfl⟩)).2
  let X' := fun l x => w x * P x (Z l x) (Z l x)
  have heq : X = X' := by
    funext l x
    unfold X X'
    rw [fluxIntrinsicTensor,fluxTensor,toDual_symm_apply]
  have hX (l) (hl : l ≤ j+1) : IntegrableOn (X' l) V radialMeasure :=
    band_moment_z_integrable hs hp (Nat.succ_pos j) hf hL₀ (hsub' l hl) hw hw'
      (hreg l hl).1 (hreg l hl).2 (hgrad l hl) hχ
      (hP.mono (fun _ hx => hx.1.1)) (fun x hx => (hjet x hx).1) hT
  let ρ := e*(1+√b₀) + √(2*L₀*(e^2*b₀+e^2))
  obtain ⟨hρ,herr⟩ := hbudget hb₀ hmem hcomp
  refine ⟨by rw [heq];exact hX,ρ,hρ,herr,?_⟩
  intro i hi' H Y₀ mixed square I T g hH hmix hval G₀ Q hQ hG₀ hsum
  let o := fun x => Z i x - c • H x
  let O := fun x => P x (o x) (o x)
  let E := bandExceptional S (U i) (θ i) (δ (i+1)*M) J
  obtain ⟨_,hgeo'⟩ := hg' ⟨i,hi'⟩ (Finset.mem_univ _) hmass hnorm hreg
    (fun l h' => hgrad l h'.le) hmoment hC' hH' hτ.1.le (hτ' ⟨i,hi'⟩)
    (hcost j (Nat.lt_succ_self _)) H (fun x => |mixed x|) (fun x => tubeMetric F x (ν x))
    hH (continuous_abs.measurable.comp hmix) (fun _ _ => Or.inl rfl) (by
      intro x hx p n s a ha'
      have h' := hval x hx p n s a ha'
      exact ⟨h'.1,congrArg abs h'.2.1⟩)
  let b := fun x => χ x^2 * ψ (D x)
  obtain ⟨hi₀,hi₁,_,hi₂,hop',_⟩ := hgeo' χ hχ hχ' hχ₁ b (Or.inr rfl) (fun _ => 1) (by
    intro x hx v n hv' hn
    simp [contDiffAt_const])
  obtain ⟨_,ho,_,hop₀⟩ := band_moment_z_measure (S := S) (j := j+1) (χ := χ)
    (W := U (j+1)) (φ := f) (η := η) (X := fun x => P x (Z i x) (Z i x)) (O := O)
    (measurableSet_gap_surface hs) hV hi₀ hi₁ hi₂ hop'
  have hθi : θ i ∈ Ioc (0:ℝ) 1 := ⟨(half_pos hϑ).trans_le (hθ i hi').1,(hθ i hi').2⟩
  obtain ⟨hwi',hri⟩ := hreg i hi'.le
  have hZ := hgrad i hi'.le
  have hpoint (x) (hx : x ∈ V) := hpt i (Finset.mem_range.mpr (hi'.trans_le hj))
    hθi hwi' hri hZ (hnorm i hi') x (hsub' _ hi' hx) F L₀ (H x) (Y₀ x) (square x)
    (contDiffAt_chartIntegrand (contMDiffOn_of_mem_maximalAtlas he)
      (contMDiffOn_symm_of_mem_maximalAtlas he) hG (htarget (ball_subset_closedBall (hp.1 hx.1.1).1))
      (norm_ne_zero_iff.mp ((norm_gapBaseNormal hs hx.1.1).trans_ne one_ne_zero)))
    (chartIntegrand_smul φ hG x) (hjet x hx).1 (hjet x hx).2
    (fun p n s a ha' => (hval x (hsub' _ hi' hx) p n s a ha').2.2)
  have hsquare (x) (hx : x ∈ V) : 0 ≤ square x :=
    ((hpoint x hx).1 _).trans (hpoint x hx).2.1
  let Y := fun x => exp (A₀*η) * (∑ n ∈ B, G₀ n x)
  obtain ⟨hy,hy',hy₀⟩ := band_moment_z_height hf hm hl hu hη.1 hA₀ (Nat.succ_pos j) hQ
    hw₀ hsquare hpart (fun x hx n hn hh =>
      ⟨(hscale x hx n hn hh).1,(hscale x hx n hn hh).2.2⟩) hG₀ hsum
  have hr' : (∫⁻ x in V ∩ E, ENNReal.ofReal (T₀ x) ∂radialMeasure) ≤ ENNReal.ofReal (e^2) := by
    have hh := (hr i hi' hf hm hl hu hwi' hri hZ hcost χ hχ' b (Or.inr rfl)).1
    have ht (x) : T₀ x = U (j+1) x * D x^(-2:ℝ) * b x := by
      rw [hTe]
      unfold w b
      ring
    simp_rw [ht]
    exact hh
  have hnorm' := band_moment_z_norm (B := E) (w := w) (T := T₀) (Y := Y)
    (P := P) (Z := Z (i+1)) (X := o) (A := Y₀) (e := e) hV hL₀ hc.1.le hθi.1.le
    (sq_nonneg e) hw₁ hT₀ (fun x hx =>
      (mul_le_mul_of_nonneg_left (hpoint x hx).2.1 (hw₁ x hx)).trans (hy' x hx))
    (by
      intro x hx
      obtain ⟨h₁,_,R',h₂,h₃⟩ := hpoint x hx
      refine ⟨h₁,R',h₂,(mul_le_mul_of_nonneg_left h₃ (hw₁ x hx)).trans_eq ?_⟩
      by_cases h : x ∈ E
      · rw [indicator_of_mem h,indicator_of_mem h,hTe];ring
      rw [indicator_of_notMem h,indicator_of_notMem h,hTe];ring)
    (hX _ hi') ho hy hT hr'
  unfold r
  rw [heq]
  refine hnorm'.trans ?_
  change √(∫ x in V, w x * O x ∂radialMeasure) ≤
    (1+c*ζ)*√(∫ x in V, X' i x ∂radialMeasure) + c*e*(1+√b₀) at hop₀
  have hmul := mul_le_mul_of_nonneg_left hy₀ (mul_nonneg hc.1.le hθi.1.le)
  unfold ρ
  exact (add_le_add_left (add_le_add hop₀ hmul) _).trans_eq (by ring)

end RemovableSingularityLean.Weights