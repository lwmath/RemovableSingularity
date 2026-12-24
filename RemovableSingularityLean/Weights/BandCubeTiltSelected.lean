/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeTiltPhysical
import RemovableSingularityLean.Weights.BandSheetBound
import RemovableSingularityLean.Weights.BandSameLabels
import RemovableSingularityLean.Weights.BandRareLater
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
# The two normal-height estimates on a retained cube

§6. Retention at a later level puts every atom in
the domain of the same-base logarithmic estimate and the uniform
height bound at the earlier level. A common list is chosen once
for the cube, before fixing its vertical line or the ray center.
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

theorem band_cube_tilt_inside {S : Set E3} {δ : ℕ → ℝ} {M : ℝ} {l m : ℕ}
    (hd : ∀ i, 0 < δ i) (hstep : ∀ i : ℕ, 1 ≤ i → δ (i+1)/δ i ≤ 1/4) (hM : 0 ≤ M)
    (hlm : l ≤ m) {x : E3} (hx : x ∈ countInterior S M δ (m+1)) :
    x ∈ S ∩ initialBand M (-1) ∧ x ∈ S ∩ initialBand M 0 ∧
    bandCutoff (δ (l+1)*M) ≤ relativeCurvatureRadius S x ∧
    x ∈ countDomain S M δ (l+1) ∧ x ∈ countInterior S M δ l := by
  obtain ⟨⟨hs,hpos,h₁,h₂⟩,h₃⟩ := hx
  have hcut := h₃.resolve_left (Nat.succ_ne_zero _)
  have hl : (l:ℝ) ≤ ((m+1 : ℕ):ℝ) := Nat.cast_le.mpr (hlm.trans (Nat.le_succ m))
  have hm := Nat.cast_nonneg (α := ℝ) (m+1)
  have hx' : x ∈ S ∩ countBand M (m+1) := by
    refine ⟨hs,hpos,?_,?_⟩ <;> linarith only [h₁,h₂]
  have h₀ : 0 < bandCutoff (δ (m+1)*M) := exp_pos _
  obtain ⟨_,hcut',hdom⟩ := band_rare_nesting hd hstep hM (Nat.lt_succ_of_le hlm) hx'
    (by linarith only [h₀,hcut])
  refine ⟨⟨hs,hpos,?_,?_⟩,⟨hs,count_band_subset _ _ hx'.2⟩,hcut',hdom,
    ⟨hs,hpos,?_,?_⟩,?_⟩
  · linarith only [h₁,hm]
  · linarith only [h₂,hm]
  · linarith only [h₁,hl]
  · linarith only [h₂,hl]
  rcases l with _|l
  · exact Or.inl rfl
  have ha : Antitone (fun i => δ (i+1)) := antitone_nat_of_succ_le fun i => by
    have H := (div_le_iff₀ (hd (i+1))).mp (hstep (i+1) (by omega))
    linarith only [H,hd (i+1)]
  have he : δ (m+1) ≤ δ (l+1) := ha (by omega)
  have hh : bandCutoff (δ (l+1)*M) ≤ bandCutoff (δ (m+1)*M) := by
    rw [bandCutoff,bandCutoff,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right he hM]
  exact Or.inr (by linarith only [hh,hcut])

theorem band_cube_tilt_selected (hN : planarFluxHarnack) (hW : planarFluxWeakHarnack)
    (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) (htarget : closedBall (0:E3) 1 ⊆ φ.target)
    {S K : Set E3} (hK : IsCompact K) (hsub : K ⊆ closedBall (0:E3) 1)
    (hfin : surfaceMeasure E3 (S ∩ K) < ⊤)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ K)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    {k : ℝ → ℝ} (hk : ContDiff ℝ 1 k)
    (hsup : Function.support k ⊆ Icc (-1) 1) (hk₀ : ∀ v, 0 ≤ k v) (hone : ∫ v, k v = 1) :
    ∃ C B₀ A₀ C₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧ 0 < A₀ ∧ 0 < C₀ ∧
    ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → (∀ i : ℕ, 1 ≤ i → δ (i+1)/δ i ≤ 1/4) →
    ∀ {l m : ℕ}, l ≤ m → ∀ {ξ ℓ ε : ℝ}, 0 < ξ → 0 < ℓ → ε ∈ Ioc (0:ℝ) (1/2) →
    ∀ᶠ M : ℝ in atTop,
    let p := bandIntermediate (δ (l+1)*M)
    let L := 8*B₀*(2*exp 1*p)
    ∀ (t : ℝ) (u : Fin 3 → ℝ) (c : E3), c ∈ countInterior S M δ (m+1) →
      (∀ z ∈ S, bandCube p t u z = bandCube p t u c → z ∈ countInterior S M δ (m+1)) →
      let e := gapBaseNormal S c c
      let a := cappedRadius S (‖c‖/100) c / 16384
      let D := relativeCurvatureRadius S
      ∃ (j : Plane →ₗᵢ[ℝ] E3) (v : ℝ → Plane → ℝ) (hv : bandCommonList S c e a L j v),
      (∀ z ∈ S, bandCube p t u z = bandCube p t u c →
        ∃ i ∈ bandAtoms S c e L, |i| ≤ L/8 ∧
          ∃ y ∈ ball (0:Plane) (1/4), c + a • (j y + v i y • e) = z) ∧
      ∀ y : Plane,
      let X := fun i => c + a • (j y + v i y • e)
      let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (X i) = bandCube p t u c)
      (∀ i ∈ I, X i ∈ S ∧ 0 < ‖X i‖ ∧ ‖X i-c‖ < ξ ∧
        ‖fderiv ℝ (v i) y‖^2 ≤ ξ ∧
        (‖gapBaseNormal S (X i) (X i)-e‖ < ξ ∨ ‖-gapBaseNormal S (X i) (X i)-e‖ < ξ) ∧
        D c / 2 ≤ D (X i) ∧ D (X i) ≤ 2*D c ∧
        ∀ r ∈ I, D (X i) ≤ 2*D (X r)) ∧
      ∀ {W : E3 → ℝ} {θ A γ η H J A' : ℝ},
      (∀ z ∈ countDomain S M δ l, 0 < W z) →
      bandRegular E3 S (countDomain S M δ l) W →
      (∀ z ∈ countDomain S M δ l, D z * ‖bandZ S W θ z‖ ≤ A) →
      bandPathModulus S (countDomain S M δ l) (bandZ S W θ) γ η H →
      ℓ ≤ η → 2*ℓ ≤ 1/16384 → 8*(A+1)*ℓ ≤ ε → H*ℓ^γ ≤ ε →
      0 ≤ A → 0 < A' →
      ∀ (B R : E3 →L[ℝ] E3), 2*‖B‖*max 1 A ≤ A' → ‖R‖*A₀ ≤ A' →
      ∀ (hθ : 0 < θ), θ ≤ 1 → ∀ (hJ : 1 ≤ J),
      ∀ r, ∀ hr : r ∈ I,
      let x := X r
      let L₀ := δ (l+1)*M
      let T := bandLength L₀
      let z := fun i => a*v i y/‖c‖
      let m := (W ∘ X) ∘ Function.invFunOn z (I : Set ℝ)
      let Z := bandZ S W θ
      let V := (fun i => B (Z (X i))) ∘ Function.invFunOn z (I : Set ℝ)
      let g := scaledKernel k L₀ J
      ∀ {P n : E3 → E3} {s : Finset ℝ} {h : ℝ → E3 → ℝ},
      let Y := fun v => bandRaise x (bandHeightForm P h x v)
      bandFrame S M δ l x P n s h →
      (∀ v, ‖x-v‖ ≤ 2*T*‖x‖ → bandCube p t u v = bandCube p t u c) →
      ∃ (hm : ∀ z' ∈ I.image z, 0 < m z') (U : ℝ → E3),
        let F := logAverage hm (Finset.mem_image_of_mem z hr) hθ
          (WithTop.coe_pos.mpr (show 0 < T from exp_pos _)) (continuous_scaledKernel hk.continuous L₀ J)
          (scaledKernel_support hsup (zero_lt_one.trans_le hJ) L₀)
        let w₀ := bandMass W x (n x)
        let Z₀ := fun t => B (Z (bandPoint x (n x) t))
        (∀ i ∈ I.image z, D x*‖U i‖ ≤ A₀) ∧
        (∀ i ∈ I.image z, ∀ j ∈ I.image z, (z r < i ∧ z r < j) ∨ (i < z r ∧ j < z r) →
          D x*‖U i - U j‖ ≤ 3*C₀ * |log (|i-z r| / |j-z r|)|) ∧
        |F - countPhi S W k θ L₀ J x| ≤ C*ε ∧
        D x/A' * ‖interiorAverage (I.image z) m g θ T V (z r) -
          interiorAverage s w₀ g θ T Z₀ 0‖ ≤ C*ε ∧
        (D x/A' * (D x/A')) * |edgeAverage (I.image z) m g θ T (fun _ _ i => R (U i)) V (z r) -
          edgeAverage s w₀ g θ T (fun _ _ i => R (Y i)) Z₀ 0| ≤ C*ε := by
  have h := band_neighbors hN hW he hG htarget hK hsub hfin hball hs hp hstat hstable
  obtain ⟨B₀,hB₀,hcover⟩ := band_cube_cover hs hp h
  obtain ⟨A₀,hA₀,hbound⟩ := band_sheet_bound hN hW he hG htarget hK hsub hfin hball
    hs hp hstat hstable
  obtain ⟨C₀,hC₀,hsame⟩ := band_same_labels he hG hK (hsub.trans htarget) hball hs hp
    hstat hstable h
  obtain ⟨C,hC,H⟩ := band_cube_tilt_physical (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hK (hsub.trans htarget) hs hp hstat hstable
    hball h hk hsup hk₀ hone
  refine ⟨C,B₀,A₀,C₀,hC,hB₀,hA₀,hC₀,?_⟩
  intro δ hd hstep l m hlm ξ ℓ ε hξ hℓ hε
  filter_upwards [H hB₀ (hd (l+1)) hξ hℓ hε,hcover (hd (l+1)),
    hbound hd (l+1),hsame hd (l+1),eventually_ge_atTop (0:ℝ)] with M hphys hcov hY hY' hM
  intro p L t u c hc hdom e a D
  obtain ⟨h₁,h₂,hcut,_⟩ := band_cube_tilt_inside hd hstep hM hlm hc
  obtain ⟨j,v,hv,_,hcover'⟩ := hcov t u c h₁ hcut
  refine ⟨j,v,hv,hcover',?_⟩
  intro y X I
  obtain ⟨hgeom,hcompare⟩ := hphys t u c h₂ hcut hv hcover' y
  refine ⟨hgeom,?_⟩
  intro W θ A γ η H₀ J A' hw hreg hZ hm hη hsm hmass hosc hA hA' B R hB hR hθ hθ'
    hJ r hr x L₀ T z m₀ Z V g P n s h₀ Y hf hint
  have hh (q) (hq : q ∈ S) (heq : bandCube p t u q = bandCube p t u c) :=
    (band_cube_tilt_inside hd hstep hM hlm (hdom q hq heq)).2.2.2
  have hD : x ∈ countDomain S M δ (l+1) :=
    (hh _ (hgeom r hr).1 (Finset.mem_filter.mp hr).2).1
  have hl : l ∈ Finset.range (l+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  exact hcompare (fun q hq heq => (hh q hq heq).2) hw hreg hZ hm hη hsm hmass hosc
    hA hA₀.le hC₀.le hA' B R hB hR hθ hθ' hJ r hr hf hint
    (hY l hl x hD P n s h₀ hf) (hY' l hl x hD P n s h₀ hf)

end RemovableSingularityLean.Weights
