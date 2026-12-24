/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeTiltSelected
public import RemovableSingularityLean.Weights.BandCubeNormal
public import RemovableSingularityLean.Weights.BandCubeChart
public import RemovableSingularityLean.OrderedLine.WeightMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two physical outputs on the ordered vertical list

§6. The bound is fixed before the
bandwidth. Only the threshold for the scale depends on the accuracy
and the modulus of continuity of the preceding field. Keep the
actual output at every center, including those near a face.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open OrderedLine MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

private theorem band_comparison_scale {A ε γ η H : ℝ} (hε : 0 < ε)
    (hγ : 0 < γ) (hη : 0 < η) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ η ∧ 2*ℓ ≤ 1/16384 ∧ 8*(A+1)*ℓ ≤ ε ∧ H*ℓ^γ ≤ ε := by
  have h : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hh : Tendsto (fun u : ℝ => H*u^γ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using (h.rpow_const (Or.inr hγ.le)).const_mul H
  have h₁ := (h.const_mul (8*(A+1))).eventually (gt_mem_nhds (by simpa using hε : 8*(A+1)*0 < ε))
  have h₂ := (h.const_mul 2).eventually (gt_mem_nhds (by norm_num : (2:ℝ)*0 < 1/16384))
  exact (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u ≤ η ∧ 2*u ≤ 1/16384 ∧
      8*(A+1)*u ≤ ε ∧ H*u^γ ≤ ε from by
    filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hη),h₂,h₁,
      hh.eventually (gt_mem_nhds hε)] with u hu ha hb hc hd
    exact ⟨hu,ha.le,hb.le,hc.le,hd.le⟩).exists

theorem band_cube_comparison (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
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
    {A : ℝ} (hA : 0 ≤ A) :
    let F := fun y n => chartIntegrand φ G (y,n)
    let D := relativeCurvatureRadius S
    let ν := fun x => gapBaseNormal S x x
    let P := fun x => joP F (x,ν x)
    ∃ B₀ K B : ℝ, 1 ≤ B₀ ∧ 1 ≤ K ∧ 1 ≤ B ∧
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → (∀ i : ℕ, 1 ≤ i → δ (i+1)/δ i ≤ 1/4) →
    ∀ {l m : ℕ}, l ≤ m → ∀ {γ η H ε ξ : ℝ}, 0 < γ → 0 < η → 0 < ε → 0 < ξ →
    ∀ᶠ M : ℝ in atTop,
    let L₀ := δ (l+1)*M
    let p := bandIntermediate L₀
    let T := bandLength L₀
    let L := 8*B₀*(2*exp 1*p)
    ∀ {W : E3 → ℝ} {θ J c : ℝ}, ∀ hθ : 0 < θ, θ ≤ 1 → ∀ hJ : 1 ≤ J, c ∈ Icc (0:ℝ) 1 →
    let Z := bandZ S W θ
    let g := scaledKernel k L₀ J
    let Φ := countPhi S W k θ L₀ J
    let X := fun x => P x (Z x) (Z x)
    (∀ z ∈ countDomain S M δ l, 0 < W z) →
    bandRegular E3 S (countDomain S M δ l) W →
    (∀ z ∈ countDomain S M δ l, D z * ‖Z z‖ ≤ A) →
    bandPathModulus S (countDomain S M δ l) Z γ η H →
    ∀ (Q : E3 → E3 →L[ℝ] E3) (O E : E3 → ℝ),
    (∀ x ∈ S, Q x = tubeMetric F x (ν x) ∨ Q x = -tubeCrossL (ν x)) →
    (∀ x ∈ countDomain S M δ (l+1), ∀ q n s a, bandFrame S M δ l x q n s a →
      let w := bandMass W x (n x)
      let V := fun y => Z (bandPoint x (n x) y)
      let Y := fun y => bandRaise x (bandHeightForm q a x y)
      let b := Z x - c • svProj (ν x) (interiorAverage s w g θ T V 0)
      O x = P x b b ∧ E x = |edgeAverage s w g θ T (fun _ _ y => Q x (Y y)) V 0|) →
    (∀ x ∈ countDomain S M δ (l+1),
      X x ∈ Icc 0 ((4*K*B^2)*(1/(D x)^2)) ∧ O x ∈ Icc 0 ((4*K*B^2)*(1/(D x)^2)) ∧
      E x ∈ Icc 0 ((4*K*B^2)*(1/(D x)^2))) ∧
    ∀ (t : ℝ) (u : Fin 3 → ℝ) (o : E3), o ∈ countInterior S M δ (m+1) →
      (∀ z ∈ S, bandCube p t u z = bandCube p t u o → z ∈ countInterior S M δ (m+1)) →
      let e := gapBaseNormal S o o
      let a := cappedRadius S (‖o‖/100) o / 16384
      ∃ (j : Plane →ₗᵢ[ℝ] E3) (v : ℝ → Plane → ℝ) (hv : bandCommonList S o e a L j v)
        (B' : E3 →L[ℝ] E3) (R : E3 → E3 →L[ℝ] E3),
      (∀ z ∈ S, bandCube p t u z = bandCube p t u o →
        ∃ i ∈ bandAtoms S o e L, |i| ≤ L/8 ∧
          ∃ y ∈ ball (0:Plane) (1/4), o + a • (j y + v i y • e) = z) ∧
      ∀ y ∈ ball (0:Plane) (1/4),
      let U := fun i => o + a • (j y + v i y • e)
      let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (U i) = bandCube p t u o)
      let z := fun i => a*v i y/‖o‖
      let w := (W ∘ U) ∘ Function.invFunOn z (I : Set ℝ)
      let V := (fun i => B' (Z (U i))) ∘ Function.invFunOn z (I : Set ℝ)
      ∃ hw : ∀ b ∈ I.image z, 0 < w b,
      ∀ r ∈ I,
        let x := U r
        x ∈ S ∧ 0 < ‖x‖ ∧ ‖fderiv ℝ (v r) y‖^2 ≤ ξ ∧
        (‖ν x-e‖ < ξ ∨ ‖-ν x-e‖ < ξ) ∧
        0 < D x ∧ (∀ i ∈ I, D x ≤ 2*D (U i)) ∧ ‖R x‖ ≤ K ∧ D x*‖V (z r)‖ ≤ B ∧
        ((∀ b, ‖x-b‖ ≤ 2*T*‖x‖ → bandCube p t u b = bandCube p t u o) →
        ∃ Y : ℝ → E3,
          (∀ i ∈ I.image z, i ≠ z r → D x*‖Y i‖ ≤ B) ∧
          (∀ i ∈ I.image z, ∀ j ∈ I.image z, (z r < i ∧ z r < j) ∨ (i < z r ∧ j < z r) →
            D x*‖Y i - Y j‖ ≤ B * |log (|i-z r| / |j-z r|)|) ∧
          |atomPhi hw hθ (WithTop.coe_pos.mpr (show 0 < T from exp_pos _))
            (continuous_scaledKernel hk.continuous L₀ J)
            (scaledKernel_support hsup (zero_lt_one.trans_le hJ) L₀) (z r) - Φ x| ≤ ξ ∧
          ‖V (z r)‖^2 - X x ≤ ε*(1/(D x)^2) ∧
          O x - ‖V (z r) - c • interiorAverage (I.image z) w g θ T V (z r)‖^2 ≤ ε*(1/(D x)^2) ∧
          E x - |edgeAverage (I.image z) w g θ T (fun _ _ i => R x (Y i)) V (z r)| ≤
            ε*(1/(D x)^2)) := by
  intro F D ν P
  have h := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  obtain ⟨C,B₀,A₀,C₀,hC,hB₀,ha₀,_,hsel⟩ :=
    band_cube_tilt_selected hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
      hk hsup hk₀ hone
  obtain ⟨A₁,_,hsheet⟩ := band_sheet_bound hN hW he hG htarget hK hsub hfin hball
    hs hp hstat hstable
  obtain ⟨K',hk',hmetric,hchart⟩ := band_cube_chart he hG htarget
  let B := max 1 (max (2*K'*max 1 A) (max (K'*A₀) (max (3*C₀) A₁)))
  have hb : 1 ≤ B := le_max_left _ _
  have hb' := zero_lt_one.trans_le hb
  have hk'' := zero_lt_one.trans_le hk'
  have hb₁ : 2*K'*max 1 A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb₂ : K'*A₀ ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hb₃ : max (3*C₀) A₁ ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hb₄ : 2*A ≤ B := by
    refine le_trans ?_ hb₁
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_max_right 1 A).trans
      (le_mul_of_one_le_left (le_max_of_le_left zero_le_one) hk')) zero_le_two
  refine ⟨B₀,K',B,hB₀,hk',hb,?_⟩
  intro δ hd hstep l m hlm γ η H ε ξ hγ hη hε hξ
  obtain ⟨ρ,τ,hρ,hτ,hfreeze⟩ := hchart hb' (lt_min hε hξ)
  let σ := min (τ/C) (1/2)
  have hσ : σ ∈ Ioc (0:ℝ) (1/2) :=
    ⟨lt_min (div_pos hτ.1 hC) (by norm_num),min_le_right _ _⟩
  have hστ : C*σ ≤ τ := (le_div_iff₀' hC).mp (min_le_left _ _)
  obtain ⟨ℓ,hℓ,hℓη,hsm,hmass,hosc⟩ := band_comparison_scale (A := A) (H := H) hσ.1 hγ hη
  filter_upwards [hsel hd hstep hlm (lt_min hρ hξ) hℓ hσ,
    band_hit_radius hs h hd (l+1),hsheet hd (l+1),
    band_frame hs hp h hd hstep (l+1),eventually_ge_atTop (0:ℝ)] with M hsel' hr hy hfr hM
  intro L₀ p T L W θ J c hθ hθ' hJ hc Z g Φ X hw hreg hZ hmod Q O E hQ hOE
  have hl : l ∈ Finset.range (l+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hj := zero_lt_one.trans_le hJ
  have hxD (x) (hx : x ∈ S) := ball_subset_closedBall (hp.1 hx).1
  have hZ' (z) (hz : z ∈ countDomain S M δ l) : 2*(D z * ‖Z z‖) ≤ B :=
    (mul_le_mul_of_nonneg_left (hZ _ hz) zero_le_two).trans hb₄
  have hn (x) (hx : x ∈ countDomain S M δ (l+1)) (q n s a)
      (hf : bandFrame S M δ l x q n s a) :=
    band_cube_normal (F := F) (Q := Q x) hs hx hf (hr l hl x hx q n s a hf) hw hθ
      hk.continuous hsup hk₀ hone hj hb' hc hk''
      (by
        obtain ⟨_,h₁,h₂⟩ := hmetric x (hxD x hx.1.1) _ (norm_gapBaseNormal hs hx.1.1)
        rcases hQ x hx.1.1 with hq|hq <;> rw [hq]
        · exact h₁
        exact h₂)
      (fun i hi hi' => (hy l hl x hx q n s a hf i hi hi').trans ((le_max_right _ _).trans hb₃))
      hZ' (hmetric x (hxD x hx.1.1) _ (norm_gapBaseNormal hs hx.1.1)).1
  constructor
  · intro x hx
    obtain ⟨q,n,s,a,hf⟩ := hfr l hl x hx
    obtain ⟨ho,he'⟩ := hOE x hx q n s a hf
    rw [ho,he']
    obtain ⟨hpos,_,hV,htan,hX,hOE'⟩ := hn x hx q n s a hf
    refine ⟨⟨hX,?_⟩,hOE'⟩
    have hu := ((hmetric x (hxD x hx.1.1) _ (norm_gapBaseNormal hs hx.1.1)).1 _ htan).2
    have hv := (le_div_iff₀' hpos).mpr (hV 0 hf.2.2.2.2.2.2.2.1)
    have hX' : X x ≤ K'*(B/D x)^2 := by
      simpa only [X,P,ν,Z,bandPoint,zero_mul,zero_smul,add_zero] using
        hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hk''.le)
    exact hX'.trans ((le_mul_of_one_le_left (by positivity : 0 ≤ K'*(B/D x)^2)
      (by norm_num : (1:ℝ) ≤ 4)).trans_eq (by ring))
  intro t u o ho hdom e a
  obtain ⟨j,v,hv,hcover,hline⟩ := hsel' t u o ho hdom
  obtain ⟨B',R,hB',hR⟩ := hfreeze o (hxD _ ho.1.1) e (norm_gapBaseNormal hs ho.1.1)
  have ha : 0 < a := div_pos (cappedRadius_pos hs (by have := ho.1.2.1; positivity)
    ho.1.1) (by norm_num)
  refine ⟨j,v,hv,B',fun x => R (Q x),hcover,?_⟩
  intro y hy' U I z w V
  obtain ⟨hgeom,hcompare⟩ := hline y
  have hmem (i) (hi : i ∈ I) : i ∈ bandAtoms S o e L :=
    hv.2.2.1.mem_toFinset.mp (Finset.mem_filter.mp hi).1
  have hmono : StrictMonoOn (fun i => v i y) (bandAtoms S o e L) :=
    hv.2.2.2.2.2.2.2 _ (ball_subset_ball (by norm_num) hy')
  have hz : StrictMonoOn z I := fun i hi k' hk₁ hik =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hmono (hmem i hi) (hmem k' hk₁) hik) ha)
      ho.1.2.1
  have hD (r) (hr' : r ∈ I) : U r ∈ countDomain S M δ (l+1) :=
    (band_cube_tilt_inside hd hstep hM hlm
      (hdom _ (hgeom r hr').1 (Finset.mem_filter.mp hr').2)).2.2.2.1
  have hU (r) (hr' : r ∈ I) : U r ∈ countDomain S M δ l := by
    obtain ⟨q,n,s,b,hf⟩ := hfr l hl _ (hD r hr')
    obtain ⟨hq,_,_,_,_,_,_,h₀,_,heq,_,hprior,_⟩ := hf
    have H₀ := (hprior 0 h₀).2.2.2
    simpa only [bandHit,hq,heq 0 h₀,bandPoint,zero_mul,zero_smul,add_zero] using H₀
  have hw' (b) (hb₀ : b ∈ I.image z) : 0 < w b := by
    obtain ⟨r,hr',rfl⟩ := Finset.mem_image.mp hb₀
    simpa only [w,Function.comp_apply,hz.injOn.leftInvOn_invFunOn hr'] using hw _ (hU r hr')
  refine ⟨hw',?_⟩
  intro r hr' x
  obtain ⟨hx,hx₀,hdist,hslope,hdir,_,_,hpair⟩ := hgeom r hr'
  have hdx := hD r hr'
  have heq : V (z r) = B' (Z x) := congrArg (fun i => B' (Z (U i)))
    (hz.injOn.leftInvOn_invFunOn hr')
  obtain ⟨hRQ,hop⟩ := hR x (hxD x hx) (hdist.trans_le (min_le_left _ _)) (ν x)
    (norm_gapBaseNormal hs hx)
    (hdir.imp (fun h => h.trans_le (min_le_left _ _)) (fun h => h.trans_le (min_le_left _ _)))
    (Q x) (hQ x hx)
  obtain ⟨q,n,s,b,hf⟩ := hfr l hl x hdx
  obtain ⟨hpos,hw₀,hv₀,htan,_⟩ := hn x hdx q n s b hf
  have hb'' : 2*‖B'‖*max 1 A ≤ B := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB' zero_le_two) (by positivity)).trans hb₁
  refine ⟨hx,hx₀,hslope.trans (min_le_right _ _),
    hdir.imp (fun h => h.trans_le (min_le_right _ _)) (fun h => h.trans_le (min_le_right _ _)),
    hpos,hpair,hRQ,?_,?_⟩
  · rw [heq]
    refine (mul_le_mul_of_nonneg_left (B'.le_opNorm _) hpos.le).trans ?_
    rw [mul_left_comm]
    have hbZ := (hZ _ (hU r hr')).trans (le_max_right 1 A)
    exact (mul_le_mul_of_nonneg_left hbZ (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) one_le_two)
        (by positivity)).trans hb'')
  intro hint
  obtain ⟨_,Y,hY,hlog,hΦ,hint',hedge⟩ := hcompare hw hreg hZ hmod hℓη hsm hmass hosc hA
    hb' B' (R (Q x)) hb'' ((mul_le_mul_of_nonneg_right hRQ ha₀.le).trans hb₂)
    hθ hθ' hJ r hr' hf hint
  refine ⟨Y,fun i hi _ => (hY i hi).trans ((le_mul_of_one_le_left ha₀.le hk').trans hb₂),
    fun i hi j' hj' hh => (hlog i hi j' hj' hh).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans hb₃) (abs_nonneg _)),?_,?_⟩
  · rw [atomPhi_eq _ _ _ _ _ (Finset.mem_image_of_mem z hr')]
    exact hΦ.trans (hστ.trans (hτ.2.trans (min_le_right _ _)))
  let V₀ := fun i => Z (bandPoint x (n x) i)
  let Y₀ := fun i => bandRaise x (bandHeightForm q b x i)
  have h₀ : V₀ 0 = Z x := by simp [V₀,bandPoint]
  have hresult := hop hw₀ hf.2.2.2.2.2.2.2.1 hθ (show 0 < T from exp_pos _)
    (continuous_scaledKernel hk.continuous L₀ J) (scaledKernel_support hsup hj L₀)
    (scaledKernel_nonneg hk₀ hj L₀) ((integral_scaledKernel hj k L₀).trans hone) hpos hc
    V₀ Y₀ (interiorAverage (I.image z) w g θ T V (z r))
    (edgeAverage (I.image z) w g θ T (fun _ _ i => R (Q x) (Y i)) V (z r))
    hv₀ htan (hint'.trans hστ) (hedge.trans hστ)
  dsimp only at hresult
  rw [h₀] at hresult
  obtain ⟨ho',he'⟩ := hOE x hdx q n s b hf
  rw [heq,ho',he']
  have hu := mul_le_mul_of_nonneg_right (min_le_left ε ξ) (by positivity : 0 ≤ 1/(D x)^2)
  exact ⟨hresult.1.trans hu,hresult.2.1.trans hu,hresult.2.2.trans hu⟩

end RemovableSingularityLean.Weights
