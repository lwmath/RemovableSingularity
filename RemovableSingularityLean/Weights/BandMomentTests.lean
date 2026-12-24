/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentJoint
public import RemovableSingularityLean.Weights.BandMomentSelectedWindow
public import RemovableSingularityLean.Weights.BandMomentSelectedCell
public import RemovableSingularityLean.Weights.BandMomentSelectedPhysical
public import RemovableSingularityLean.Weights.BandMomentPotentialChart
public import RemovableSingularityLean.Weights.BandMomentCount
public import RemovableSingularityLean.Weights.BandMomentLastTest
import RemovableSingularityLean.Weights.BandCubeContinuous
import RemovableSingularityLean.LocalGeometry.ChartBounds
import RemovableSingularityLean.LocalGeometry.JORadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-!
# The annular tests in the induction on the moment

§7. The final additive constant is fixed before the
stopping threshold. The provisional moment bound may depend on the
number of levels. The maximizing index is common to all annuli.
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

theorem band_moment_tests (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk' : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1)
    (heven : Function.Even k) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hmon : Monotone ψ)
    (hl : ∀ z, z ≤ -1 → ψ z = 0) (hu : ∀ z, 0 ≤ z → ψ z = 1)
    (hder : ∀ z, deriv ψ z ≤ 2) {α A₀ : ℝ} (ha : 0 < α) (ha' : α < 1) (hA₀ : 0 < A₀) :
      ∃ a : ℝ, 0 < a ∧ ∀ β ξ : ℝ, α < β → β < 1 → 0 < ξ →
      4*ξ < min (1-β^2) (a/2)/2 →
      ∃ L₁ : ℝ, ∃ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
      ∃ A C : ℝ, 0 ≤ C ∧
      ∃ᶠ ϑ in 𝓝[>] (0:ℝ), ϑ ∈ Ioo (0:ℝ) α ∧
      let B₀ := exp (2 * log (2 * α / ϑ)) * (1 + (A₀+1)*α + log (2 * α / ϑ))
      ∀ C₁ : ℝ, 1 ≤ C₁ →
      ∃ᶠ J : ℝ in atTop, 0 < J ∧
      ∃ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioc (0:ℝ) (1/6) ∧ c < (1/1000)*η/8 ∧
      ∀ n : ℕ, 0 < n → (∀ i < n, ϑ < bandExponent α c i) →
      ϑ/2 ≤ bandExponent α c n → bandExponent α c n ≤ ϑ →
      n * c ≤ log (2 * α / ϑ) →
      ∃ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) 1 ∧
      ∃ d : ℝ, 0 < d ∧ 40*d ≤ ε ∧
      ∀ δ : ℕ → ℝ, δ 1 = d → (∀ i, 0 < δ i) →
      (∀ i : ℕ, 1 ≤ i → δ (i+1)/δ i ≤ min (1/4) ((1/1000+1/20)*ϑ/12)) →
      ∃ᶠ K₀ : ℝ in atTop, ∃ H : ℝ, 8 ≤ H ∧
      ∃ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ ∧ 3*τ ≤ 1/2 ∧ ∀ᶠ M : ℝ in atTop,
      let W := bandIterate S α ε M δ k J c
      let V := countInterior S M δ
      let f := fun j => bandMomentDensity S (W j) ψ η M δ j
      let costs := fun i => bandStepCosts S M δ i (initialWeight S α ε M) (W i)
        k α J c ψ η C₁ H τ
      let Φ := fun i => countPhi S (W i) k (bandExponent α c i) (δ (i+1)*M) J
      0 ≤ M → 0 < initialMass S α ε M →
      (∀ i ≤ n, (∀ l < i, 0 < countNormalizer (countCore S M δ (l+1)) (W l) (Φ l) c) ∧
        IntegrableOn (W i) (countCore S M δ i) radialMeasure ∧
        (∫ x in countCore S M δ i, W i x ∂radialMeasure) = 1 ∧
        (∀ x ∈ countDomain S M δ i, 0 < W i x) ∧
        bandRegular E3 S (countDomain S M δ i) (W i) ∧
        (i < n → bandRegular E3 S (countDomain S M δ (i+1)) (Φ i))) →
      (∀ i ≤ n, ∀ x ∈ countDomain S M δ i,
        relativeCurvatureRadius S x * ‖bandZ S (W i) (bandExponent α c i) x‖ ≤ B₀) →
      ∀ i < n, (∀ l ≤ i, IntegrableOn (f l) (V l) radialMeasure ∧ (∫ x in V l, f l x ∂radialMeasure) ≤ K₀) →
        (∀ l ≤ i, costs l) →
        let j := i+1
        ∃ (χ : E3 → ℝ) (F : Finset ℕ) (u s : ℕ → E3 → ℝ) (R : ℕ → ℝ)
          (B T Z X P D : ℝ),
          let U := countCore S M δ j
          let t := bandCutoff (δ (j+1)*M)/1000
          let g := fun n => bandAnnularMomentDensity (W j) (u n) (s n) ψ η t (R n)
          let m := ∑ n ∈ F, ∫ x in U, g n x ∂radialMeasure
          ContinuousOn χ U ∧ (∀ x ∈ U, χ x ^ 2 ≤ 1) ∧ (∀ x ∈ V j, χ x = 1) ∧
          (∀ x ∈ U, χ x ^ 2 = ∑ n ∈ F, (u n x)^2) ∧
          (∀ x ∈ U, ∀ n ∈ F, u n x ≠ 0 →
            let d := relativeCurvatureRadius S x
            0 < s n x ∧ s n x ≤ A*(‖x‖ / R n)*d ∧ |log d - log (s n x)| ≤ A) ∧
          (∀ n ∈ F, IntegrableOn (g n) U radialMeasure) ∧
          0 ≤ B ∧ 0 ≤ T ∧ D^2 = Z + X - 2*P ∧
          Z ≤ β^2*B + ξ * (B + η^2*m) + C ∧
          3/4 * X + a*η*T ≤ P + ξ/4 * (B + η^2*m) + C ∧
          a*η^2*m ≤ X + L₁*η^2 * (B + η^2*m) + C ∧
          B ≤ √B * D + ξ * (B + η^2*m + η*T) + C := by
  let F := fun y n => chartIntegrand φ G (y,n)
  have hc := contMDiffOn_of_mem_maximalAtlas he
  have hi := contMDiffOn_symm_of_mem_maximalAtlas he
  obtain ⟨l,_,hl₀,_,hjet⟩ := chartIntegrand_bounds hc hi hG (isCompact_closedBall _ _) htarget
  have hh := chartIntegrand_smul φ hG
  have hf (x) (hx : x ∈ ball (0:E3) 1) (n) (hn : n ≠ 0) :
      ContDiffAt ℝ 3 (Function.uncurry F) (x,n) :=
    contDiffAt_chartIntegrand hc hi hG (htarget (ball_subset_closedBall hx)) hn
  have hb (x) (hx : x ∈ ball (0:E3) 1) (n : E3) (hn : ‖n‖ = 1) :=
    (hjet x (ball_subset_closedBall hx) n hn).1.1
  have hell (x) (hx : x ∈ ball (0:E3) 1) (n : E3) (hn : ‖n‖ = 1) (w : E3) (hw : ⟪n,w⟫ = 0) :=
    ((hjet x (ball_subset_closedBall hx) n hn).2.2 w hw).trans_eq
      (chart_vertical_hessian ((hf x hx n (norm_ne_zero_iff.mp
        (hn.trans_ne one_ne_zero))).of_le (by decide)) w w).symm
  have hcont := (band_cube_continuous (g := fun _ => 1) he hG htarget hs hp
    (fun _ _ _ _ _ _ => ⟨contDiffAt_const,rfl⟩)).2
  obtain ⟨K₁,L,hK₁,hL,hP,hjoint⟩ :=
    band_moment_joint hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  obtain ⟨q,C,J₁,hC,hJ₁,hq,hframe,hqb,htensor⟩ :=
    band_moment_potential_chart he hG htarget hs hp
  obtain ⟨C₀,K₀,r₁,hC₀,hK₀,hr₁,hphysical⟩ :=
    band_moment_selected_physical hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  obtain ⟨r₂,hr₂,hcell⟩ := band_moment_selected_cell (F := F) hl₀ hb hh hf hell
  obtain ⟨r₃,hr₃,hlast⟩ := band_moment_last_test (F := F) hl₀ hb hh hf hell
  obtain ⟨H,d,k₀,D₀,L₀,N₀,K₂,J₀,A,hA,hH,hd,hd',_,hk₀,hD₀,hL₀,hN₀,hK₂,hJ₀,B₀,hB₀,B,hB,hwin⟩ :=
    band_moment_selected_window (F := F) hl₀ hb hh hf hell (lt_min hr₁ (lt_min hr₂ hr₃))
  obtain ⟨C',U,V₀,hC',hU,hV₀,hscale⟩ := hphysical hA.le
  let a := min (svAreaFactor*l/4) (l/8)
  have harea := svAreaFactor_pos
  have hapos : 0 < a := by unfold a; positivity
  refine ⟨a,hapos,?_⟩
  intro β ξ hβ hβ' hξ hgap
  let Cs := (J₀^2/l + 3*J₀)/(l/2)
  let H₀ := (4+4*(1/l))*(1+Cs)
  let M₀ := svAreaFactor*(K₀*(A*C₀))
  let P := K₀*(A*C₀)^2
  have hCs : 0 ≤ Cs := by unfold Cs; positivity
  have hH₀ : 0 ≤ H₀ := by unfold H₀; positivity
  have hP₀ : 0 ≤ P := by unfold P; positivity
  obtain ⟨v₀,η₀,hv₀,hη₀,htest⟩ := hlast (M := M₀) (β := β) (b₀ := A)
    hξ hH₀ hK₁ hC hJ₁.le hP₀ hC'.le hU hV₀ hJ₀.le
  let b := (α+β)/2
  let Γ := 2*β^2*(b/α)^2/(β^2-b^2)
  let p := 5*K₂^2+D₀^2
  let v := min (min 1 (ξ^2/(192*p))) (min (ξ/(Γ*(L+1))) v₀)
  have hv : 0 < v := by
    have hb' : 0 < b := by unfold b; linarith only [ha,hβ]
    have hden := sub_pos.mpr (pow_lt_pow_left₀ (show b < β by unfold b; linarith only [hβ])
      hb'.le (by norm_num : (2:ℕ) ≠ 0))
    have hβ₀ := ha.trans hβ
    have hg : 0 < Γ := by unfold Γ; positivity
    have hp' : 0 < p := by unfold p; positivity
    unfold v
    positivity
  obtain ⟨σ,L₁,hσ,hL₁,hsmall⟩ := band_moment_window_tolerance ha hβ hξ hl₀ hK₂ hN₀
    hCs hA B₀ hB₀ L B D₀ k₀ d v₀
  obtain ⟨η₁,hη₁,hη₁',hηs⟩ := hsmall η₀ hη₀
  refine ⟨L₁,Eventually.frequently ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη₁ zero_lt_one)] with η hη
  have hη' := hη.2.trans_le (min_le_left _ _)
  obtain ⟨hηu,habs,C₂,hC₂,hz,hcost₁,hcost₂,hζs⟩ := hηs η ⟨hη.1,hη'⟩
  let L' := exp (η*A)
  let D := L'*(1+B)
  let Cc := D*(√(v*η^2/(D*(A^2*L'))))^(-η) + L'*B
  let Cz := Γ*(L*Cc+1)
  let C₅ := (1+Cs)*(3*Cc + 2*(1/l)*Cz)
  obtain ⟨C₆,hC₆,hfinal⟩ := htest (η := η) (Cc := Cc) (C₅ := C₅) ⟨hη.1,hη'.le.trans hη₁'⟩ hC₂
  refine ⟨⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩,A,C₆,hC₆,Eventually.frequently ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha] with ϑ hϑ
  obtain ⟨ζ,hζ,hlog⟩ := hζs hϑ.1 hϑ.2
  refine ⟨hϑ,?_⟩
  intro A' C₁ hC₁
  have hA' : 0 ≤ A' := by
    have hg := log_nonneg ((one_le_div hϑ.1).mpr (by linarith only [ha,hϑ.2] : ϑ ≤ 2*α))
    unfold A'
    positivity
  have hϑ' := (hϑ.2.trans ha').le
  obtain ⟨J₂,hJ₂,hJs⟩ := hjoint hk hsup hk' hone heven hA' hϑ.1 hϑ'
    (η := η) ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩
    (mul_pos (by norm_num : (0:ℝ) < 2) hv₀) hA hζ hv
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop J₂] with J hJ
  have hJ' := zero_lt_one.trans_le (hJ₂.trans hJ)
  obtain ⟨c₀,hc₀,hc₀',hcs⟩ := hJs J hJ
  refine ⟨hJ',Eventually.frequently ?_⟩
  have hηp := hη.1
  have hcη : 0 < (1/1000)*η/8 := by positivity
  filter_upwards [Ioc_mem_nhdsGT hc₀,Ioo_mem_nhdsGT hcη] with c hc hc'
  have hc₁ := hc.2.trans hc₀'
  have hc₂ := hc₁.trans_lt (by norm_num : (1:ℝ)/6 < 1)
  refine ⟨⟨hc.1,hc₁⟩,hc'.2,?_⟩
  rintro (_|m) hn hbefore hlo _ hnc
  · exact (Nat.lt_irrefl _ hn).elim
  have hθ (i) (hi : i < m+1) : bandExponent α c i ∈ Icc (ϑ/2) 1 := by
    refine ⟨(half_lt_self hϑ.1).le.trans (hbefore i hi).le,?_⟩
    exact (mul_le_of_le_one_right ha.le
      (pow_le_one₀ (sub_nonneg.mpr hc₂.le) (sub_le_self _ hc.1.le))).trans ha'.le
  apply Eventually.frequently
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε hε
  refine ⟨hε,ε/40,div_pos hε.1 (by norm_num),by linarith only [hε.1],?_⟩
  intro δ _ hd₀ hstep
  have hsep (l) (hl : 1 ≤ l) := (hstep l hl).trans (min_le_left _ _)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (0:ℝ)] with K₃ hK₃
  refine ⟨8,le_rfl,Eventually.frequently ?_⟩
  have hdata := hcs c hc (ε := ε) ha ha'.le hK₃ hC₁ (le_refl 8) hc'.2 hd₀ hstep m hθ
    hψ hmon hl hu
  filter_upwards [hdata,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/6)] with τ ht hτ
  have hτ' : 3*τ ≤ 1/2 := by linarith only [hτ.2]
  refine ⟨hτ.1,hτ',?_⟩
  filter_upwards [ht,hscale hd₀ hsep m,eventually_ge_atTop (400*((m+1:ℕ):ℝ)+8)]
    with M hjoint' hphys hM
  intro W V density costs Φ hM₀ hmass hreg hgrad j hj hmoment hcost
  have hj' : j+1 ≤ m+1 := hj
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hm' : 400*((j+1:ℕ):ℝ)+8 ≤ M :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj') (by norm_num : (0:ℝ) ≤ 400)) 8).trans hM
  let θ := bandExponent α c
  have hθ' : |θ (j+1)| ≤ 1 := by
    have hc₃ := sub_nonneg.mpr hc₂.le
    change |α * (1-c)^(j+1)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg ha.le (pow_nonneg hc₃ _))]
    exact (mul_le_of_le_one_right ha.le (pow_le_one₀ hc₃ (sub_le_self _ hc.1.le))).trans ha'.le
  let t := bandCutoff (δ (j+1+1)*M)/1000
  obtain ⟨hnorm,hiW,honeW,hwpos,hwreg,_⟩ := hreg _ hj'
  obtain ⟨N',χ,h,w,P',A₂,T₀,hχ,hχ',hχ₁,hpart,he',hcmp,ho,hK',hfields⟩ :=
    hwin hs hp hstat hstable hcont (Nat.succ_pos j) hm' (by norm_num : (2:ℝ) ≤ 8)
      hwpos hwreg hψ hmon hl hu hder hηp hηu t (θ (j+1)) σ ξ hθ' hσ hξ
  choose hR hs' hp' hstat' hsub' hn' hsel hr hhlip hwlip hcl hzero hval
    hlf hbuf hdiff hiE hiM hig hmg hiv heV hip heP hZ hiX hiY hiZ hsq hiH hH₁
    R₁ U₁ W₁ Z₂ hflux henergy hstab using hfields
  let N := Finset.range N'
  let R := fun n => min 1 (16 * growthRadius n)
  let O := {y : E3 | 1/64 < ‖y‖ ∧ ‖y‖ < 1/4}
  let T := fun n => {y : E3 | R n • y ∈ S} ∩ O
  let I₀ := countCore S M δ (j+1)
  let z := fun n (x : E3) => (R n)⁻¹ • x
  let u := fun n x => (T n).indicator (h n) (z n x)
  let s := fun n => fluxRadius (T n) (P' n) d k₀
  let f := fun n y => h n y * √(w n y * bandPsi ψ η t (s n y))
  have hcomp (x) (hx : x ∈ I₀) (n) (_ : n ∈ N) (hu' : u n x ≠ 0) :=
    hcmp x hx n (.inl hu')
  have hreg' (l) (hl : l ≤ j+1) :=
    (hreg l (hl.trans hj')).2.2.2
  obtain ⟨hiV,ρ,hρ,hρ',i,hi',Yb,square,mass,B₂,hsqm,hmass',hB₂,hfield,
    hQ,hrec,d₀,hB₂',hdiv,hid,hweak,E,hE,_,_,hcurl,hres⟩ :=
    hjoint' j hjm hmass hnorm (fun l hl => ⟨(hreg' l hl).1,(hreg' l hl).2.1⟩)
      (fun l hl => hgrad l (hl.trans hj')) hmoment (fun l hl => hcost l (Nat.le_of_lt_succ hl))
      hiW χ hχ hχ' hχ₁ (B := N) (O := T) (R := R) (w := w) (h := h) (s := s)
      (fun n _ => ⟨(hR n).1,measurableSet_gap_surface (hs' n),hzero n,hval n,
        (hlf n).continuousOn.aestronglyMeasurable (measurableSet_gap_surface (hs' n)),
        hiM n,hig n⟩) hpart hcomp
  have hcore (x) (hx : x ∈ I₀) := (count_core_subset S M δ (j+1) hx).1.1
  obtain ⟨herr,hres'⟩ := hres q (fun x hx => hframe x (hcore x hx))
  have hi'' := hi'.trans (Nat.le_succ j)
  obtain ⟨_,_,hphy⟩ := hphys j hjm i hi' (hreg' i hi'').1 (hreg' i hi'').2.1
    hk.continuous hsup hk' hone hJ' (hϑ.1.trans (hbefore i (hi'.trans_lt hj)))
    hsqm hmass' hB₂ hfield hK₁ hC hJ₁.le hB₂' hdiv hid hweak hE hcurl hq hqb htensor herr
  have hd₁ : d ∈ Ioc (0:ℝ) r₁ := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hd₂ : d ∈ Ioc (0:ℝ) r₂ :=
    ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hd₃ : d ∈ Ioc (0:ℝ) r₃ :=
    ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsc (n : ℕ) := hphy (χ := h n) (f := f n) (hR n) hd₁ hd' hk₀.1 ho
    (hs' n) (hp' n) (hstat' n) (hsel n) (hn' n).choose_spec.1 (hn' n).choose_spec.2
    (hlf n) (hbuf n) (fun _ _ h' => left_ne_zero_of_mul h') (hcl n)
    (fun x hx hu' => (hcmp x hx n (.inl hu')).2.1) (hiM n) (hiE n)
  choose _hsub hmeas hopen _hgerm _hc hZ₀ _hperp hweak' _hdec hpos hiA hL₂ hL₃ hsign
    hiR hR' hR'' hE₃ Y D₁ hEq htangent hiG hG' htr hacl using hsc
  have hres₂ := hres' (fun n _ => ⟨hL₂ n,hL₃ n⟩)
  rw [mul_div_cancel_left₀ v₀ (by norm_num : (2:ℝ) ≠ 0)] at hres₂
  let I := countDomain S M δ (i+1)
  have hI : I₀ ⊆ I := fun _ hx =>
    (band_rare_nesting hd₀ hsep hM₀ (Nat.lt_succ_of_le hi') hx.1
      (hx.2.resolve_left (Nat.succ_ne_zero _)).le).2.2
  let Y₀ := fun n (y : E3) => R n •
    (‖R n • y‖⁻¹ • svProj (gapBaseNormal S (R n • y) (R n • y)) (Yb (R n • y)))
  let A₁ := fun n (y : E3) => (R n/‖R n • y‖)^2*square (R n • y)
  let Q₁ := fun n (y : E3) => mass (R n • y)*(R n^2*q (R n • y))
  let U₂ := fun n (y : E3) => (R n/‖R n • y‖)^2*B₂ (R n • y)
  have hcells (n : ℕ) := hcell (χ := h n) (w := w n) (Y₀ := Y₀ n) (Y := Y n)
    (θ := θ (j+1)) (W₀ := W (j+1)) (d₀ := d₀) (a := A₁ n) (q := Q₁ n) (u := U₂ n)
    (C := C) (J := J₁) (t := t) (hR n) hd₂ hd' hk₀.1 hL₀ hψ hmon hl hu hηp ho
    (hs' n) (hp' n) (hstat' n) (hn' n) (hsel n) (hr n) hI
    (fun x hx => hwpos x (count_core_subset S M δ (j+1) hx)) (hhlip n) (hwlip n)
    (hcl n) (hval n) (hlf n) (hbuf n) (hdiff n) (hZ n) (hiX n) (hiY n) (hiZ n)
    (hiH n) (hmeas n) (hopen n) (hZ₀ n) (by
      have h := hweak' n
      simp only [neg_neg] at h
      exact h)
    (fun y hy => htensor (R n) (hs' n) y hy hy.1) (fun y hy => (hpos n y hy).2.2)
    (hiA n) (hsign n) (hiR n) (hEq n)
    (fun y hy => ⟨(htangent n y hy).1,(htangent n y hy).2.1⟩) (htr n)
  choose hgeom hi₁ hx₁ hz₁ hp₁ hjump using hcells
  let e := fun n x => (‖x‖/R n) * (T n).indicator
    (fun y => ‖gapBaseGradient (T n) (h n) y‖) (z n x)
  let V' := {y : E3 | 6/256 < ‖y‖ ∧ ‖y‖ < 40/256}
  let K' := {y : E3 | 5/256 ≤ ‖y‖ ∧ ‖y‖ ≤ 44/256}
  let G' := fun n (y : E3) => F ((0:E3) + R n • y)
  let r := fun n => fluxAdjustedRadius (G' n) (T n) (P' n) d k₀
  let Z := fun n y => ‖y‖⁻¹ • bandZ (T n) (w n) (θ (j+1)) y
  let X := fun n y => bandMomentSlope ψ η t (s n y) •
    gapBaseGradient (T n) (fun x => log (r n x)) y
  let D₂ := fun n y => bandMomentSlope ψ η t (s n y) •
    fluxIntrinsicTensor (G' n) (T n) y (gapBaseGradient (T n) (fun x => log (r n x)) y)
  let H₁ := fun n y => (2*√(w n y * bandPsi ψ η t (s n y))) • gapBaseGradient (T n) (h n) y +
    (θ (j+1)*f n y) • (‖y‖⁻¹ • bandR (T n) y)
  let V₁ := fun n y => (f n y/‖y‖)^2 +
    (√(w n y * bandPsi ψ η t (s n y)) * ‖gapBaseGradient (T n) (h n) y‖)^2
  let Tr := fun n => (fluxTraceSum (fluxContributing (T n) (P' n) V' d k₀) (A₂ n) (T₀ n)
    (fun y => f n y ^ 2 / s n y)).toReal
  let X₂ := fun n => ∫ y in T n, f n y^2*⟪D₂ n y,X n y⟫ ∂(surfaceMeasure E3)
  let ZX := fun n => ∫ y in T n, f n y^2*⟪D₂ n y,Z n y⟫ ∂(surfaceMeasure E3)
  let W₀ := fun n => ∫ y in T n, fluxOrdinaryEnergy (T n) (f n) y ∂(surfaceMeasure E3)
  have hχ₂ (x) (hx : x ∈ I₀) : χ x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hχ' x hx)
  obtain ⟨hVs,hZs,hWs,hXs,hms⟩ := band_moment_window_count (I := F) (χ := χ)
    (F := N) (u := u) (e := e) (s := fun n => s n ∘ z n) (R := R)
    (δ := δ) (k := k) (J := J) (H := 8) (C₀ := C₂) (C₁ := C₁)
    (D₀ := D₀) (k₀ := k₀) (d₀ := d) (L₀ := L₁)
    ha hβ hξ hgap hσ hl₀ hK₂ hN₀ (hB₀ σ) (min_le_left _ _) (min_le_right _ _) hQ
    hc.1.le hc₂ hζ.le hρ hj hs hp hψ hmon hl hu hηp hηu hτ'
    (mul_nonneg (hd₀ _).le hM₀) hA hB.le hL.le hmass ⟨hε.1.le,hε.2⟩ hCs hv₀
    X₂ ZX Tr W₀ W₁ Z₂ R₁ U₁ (fun _ _ => ENNReal.toReal_nonneg)
    (hlog hnc) habs hL₁ hz hcost₁ hcost₂ (hcost j le_rfl) hiW honeW
    (fun x hx => hP x (hcore x hx)) hχ hχ₂ hχ₁ hpart he' (fun x hx n _ => hcmp x hx n)
    hiV (fun n _ => ⟨hig n,hiv n,hip n⟩) (fun n _ => hflux n)
    (fun n _ => henergy n) (fun n _ => hstab n) hrec hρ'
  have hVs' := (Finset.sum_congr (show N = N from rfl) (fun n _ => heV n)).ge.trans hVs
  have hZs' := (Finset.sum_congr (show N = N from rfl)
    (fun n _ => (heP n).trans (hz₁ n).symm)).ge.trans hZs
  have hxsum := Finset.sum_congr (show N = N from rfl) (fun n _ => hx₁ n)
  have hpsum := Finset.sum_congr (show N = N from rfl) (fun n _ => hp₁ n)
  rw [← hxsum,← hpsum] at hXs
  rw [← hxsum] at hms
  let R₀ := fun n (y : E3) => R n^2*d₀ (R n • y) - A₁ n y - Q₁ n y - U₂ n y
  let L₂ := fun n (y : E3) => R n^2*E (R n • y)
  let R₂ := fun n y => f n y^2*(|R₀ n y| + s n y^2*|R₀ n y|^2)
  let R₃ := fun n y => f n y^2*(|L₂ n y| + s n y^2*|L₂ n y|^2)
  let E₃ := fun n y => f n y^2*(s n y^2*((R n^2*d₀ (R n • y))^2 + (L₂ n y)^2))
  have hsize (n : ℕ) (_ : n ∈ N) : ‖(0:E3)‖ + |R n| / 2 ≤ 1 / 2 := by
    rw [norm_zero,zero_add,abs_of_pos (hR n).1]
    exact div_le_div_of_nonneg_right (hR n).2 (by norm_num)
  have hlast' := hfinal (H := H) (a := a) (L₀ := L₁)
    hψ hmon hl hu hder hd₃ hk₀.1 hQ (Finset.sum_nonneg (s := N) (fun n _ => hmg n)) hapos.le
    t N (fun _ => 0) R T (fun _ => V') (fun _ => K') P' (fun _ => O) A₂ T₀
    f A₁ Q₁ U₂ R₀ Y Z H₁ D₁ hsize (fun n _ => hs' n) (fun n _ => hp' n) (fun _ _ => ho)
    (fun n _ => hstat' n) (fun _ _ => hK') (fun n _ => hsub' n) (fun n _ => hsel n)
    (fun n _ => hlf n) (fun n _ => hbuf n) V₁ R₂ R₃ E₃ (fun n _ => hgeom n)
    (fun n _ => hi₁ n) rfl hZs' hXs hms (fun n _ y hy hfy => (htangent n y ⟨hy,hfy⟩).2.2)
    (fun n _ => ⟨hiG n,hiE n⟩) (fun n _ p' hp' => (hacl n p' hp').mono
      fun _ hh' hθ' _ => hh' hθ')
    hWs hVs' hres₂.1 hres₂.2 (fun n _ => (hsq n).trans_eq (heV n))
    (fun n _ => (hH₁ n).trans_eq (congrArg (fun x => 8*J₀*x) (heV n)))
    (fun n _ => hR' n) (fun n _ => hR'' n) (fun n _ => hE₃ n) (fun n _ => hG' n)
  have hdone := hlast' (fun hfin' =>
    (Finset.sum_le_sum (s := N) fun n hn => hjump n (hfin' n hn)).trans_eq
      (Finset.sum_add_distrib))
  exact ⟨χ,N,u,fun n => s n ∘ z n,R,_,_,_,_,_,_,hχ,hχ₂,hχ₁,hpart,hcomp,
    fun n _ => hig n,hQ,hdone⟩

end RemovableSingularityLean.Weights
