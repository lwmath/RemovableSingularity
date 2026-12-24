/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCubeTiltScale
import RemovableSingularityLean.Weights.BandLaterHit
import RemovableSingularityLean.Weights.BandTiltActual
import RemovableSingularityLean.Weights.BandCommonGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometry of every actual atom on a common cube fiber

§6. Use the same common graph list for vertical projection,
metric comparison and normal intersections. The center of a ray and
the atoms on that ray are chosen after the smallness threshold.
No condition excluding faces is used in the geometric comparisons.
-/

public section

namespace RemovableSingularityLean.Weights

open Bundle Set Metric Filter Manifold Real LocalGeometry RemovalCriteria OneSidedCurvature
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

private theorem band_cube_tilt_normal {j : Plane →ₗᵢ[ℝ] E3} {e : E3} {w : Plane} {b : ℝ}
    (he : ‖e‖ = 1) (hb : 3/4 ≤ b) (hu : ‖w‖ ^ 2 + b ^ 2 = 1) :
    ‖j w + b • e - e‖ ≤ 2*‖w‖ := by
  have hb₁ : b ≤ 1 := by nlinarith only [hu,sq_nonneg ‖w‖]
  have hb₂ : |b-1| ≤ ‖w‖ := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hb₁)]
    nlinarith only [hu,hb₁,hb,norm_nonneg w]
  rw [add_sub_assoc,show b • e - e = (b-1) • e by rw [sub_smul,one_smul]]
  apply (norm_add_le _ _).trans
  rw [j.norm_map,norm_smul,he,Real.norm_eq_abs,mul_one,two_mul]
  exact add_le_add le_rfl hb₂

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

theorem band_cube_tilt (he : ContMDiffOn I₃ I₃ ∞ φ φ.source)
    (hi : ContMDiffOn I₃ I₃ ∞ φ.symm φ.target)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {S : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0, closedBall x (‖x‖ / 20) ⊆ P₀ ∩ k)
    (h : bandNeighbors S) {B d ξ ℓ : ℝ} (hB : 1 ≤ B) (hd : 0 < d)
    (hξ : 0 < ξ) (hℓ : 0 < ℓ) :
    ∀ᶠ M : ℝ in atTop,
    let p := bandIntermediate (d*M)
    let L := 8*B*(2*exp 1*p)
    0 < p ∧ 2*exp 1*p ≤ 1/2 ∧
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1/2 ∧ 2*q + 4*exp 1*p ≤ 1/4 ∧ 2*q + 4*exp 1*p ≤ ξ ∧
    ∀ (t : ℝ) (u : Fin 3 → ℝ) (c : E3), c ∈ S ∩ initialBand M 0 →
      bandCutoff (d*M) ≤ relativeCurvatureRadius S c →
      let e := gapBaseNormal S c c
      let a := cappedRadius S (‖c‖/100) c / 16384
      let R := relativeCurvatureRadius S
      ∀ {j : Plane →ₗᵢ[ℝ] E3} {v : ℝ → Plane → ℝ} (hv : bandCommonList S c e a L j v),
      ∀ y : Plane,
      let X := fun i => c + a • (j y + v i y • e)
      let I := hv.2.2.1.toFinset.filter (fun i => bandCube p t u (X i) = bandCube p t u c)
      (∀ i ∈ I, y ∈ ball (0:Plane) (1/4) ∧ X i ∈ S ∧ 0 < ‖X i‖ ∧ ‖X i-c‖ < ξ ∧
        ‖D (v i) y‖^2 ≤ ξ ∧
        (‖gapBaseNormal S (X i) (X i)-e‖ < ξ ∨ ‖-gapBaseNormal S (X i) (X i)-e‖ < ξ) ∧
        R c / 2 ≤ R (X i) ∧ R (X i) ≤ 2*R c) ∧
      ∀ r ∈ I,
      let x := X r
      ∃ (w : Plane) (b : ℝ) (τ : ℝ → ℝ),
        let n := j w + b • e
        ‖n‖ = 1 ∧ ‖n-e‖ < ξ ∧ 3/4 ≤ b ∧ ‖w‖ ^ 2 + b ^ 2 = 1 ∧
        (n = gapBaseNormal S x x ∨ n = -gapBaseNormal S x x) ∧
        τ r = 0 ∧ StrictMonoOn τ (bandAtoms S c e L) ∧
        (∀ i ∈ bandAtoms S c e L, ∀ l ∈ bandAtoms S c e L, i < l →
          |(τ l-τ i)-(v l y-v i y)| ≤ q*(v l y-v i y)) ∧
        (∀ i ∈ bandAtoms S c e L, x + (a*τ i) • n ∈ S ∧
          y + τ i • w ∈ ball 0 1 ∧ v r y + τ i*b = v i (y + τ i • w) ∧
          ∀ l : ℝ, y + l • w ∈ ball 0 1 → v r y + l*b = v i (y + l • w) → l = τ i) ∧
        ∀ i ∈ I, R x / 2 ≤ R (X i) ∧ R (X i) ≤ 2*R x ∧
          3*a*(|τ i| * ‖w‖) ≤ ℓ*cappedRadius S (‖X i‖/100) (X i) := by
  obtain ⟨C,K,hC,hK,hactual⟩ := band_tilt_actual he hi hG hk hsub
  obtain ⟨A,hA,hgap⟩ := band_common_gap he hi hG hk hsub
  filter_upwards [hball,band_cube_tilt_near hs hp h hd hξ,
    band_cube_tilt_scale (A := A) (C := C) (K := K) hd hB hξ
      (lt_min hℓ (by norm_num : (0:ℝ) < 1/8))] with M hball' hnear hM
  intro p L
  let ρ := 16384*L / bandCutoff (d*M)
  let ε := K*ρ
  let q := 4*(C*ε^2)
  obtain ⟨hp',hρ,hp₀,_,hε,hρℓ,hq,hq₁,hq₂,hKξ,hAξ,hAξ'⟩ := hM
  refine ⟨hp',hp₀,q,by unfold q;positivity,?_,hq₁,hq₂,?_⟩
  · change C*ε^2 ≤ 1/8 at hq
    unfold q
    linarith only [hq]
  intro t u c hc hcut e a R j v hv y X I
  rcases I.eq_empty_or_nonempty with hI|⟨i₀,hi₀⟩
  · simp [hI]
  have hc' := hc.2.1
  have hc₁ := mem_ball_zero_iff.mp (hp.1 hc.1).1
  have ha : 0 < a := div_pos (cappedRadius_pos hs (by positivity) hc.1) (by norm_num)
  have hcap : a ≤ ‖c‖/100/16384 :=
    div_le_div_of_nonneg_right (cappedRadius_le_cap (by positivity) S c) (by norm_num)
  have ha' : 2*a ≤ 1 := by linarith only [hc₁,hcap]
  have hwin : closedBall c (2*a) ⊆ P₀ ∩ k :=
    (closedBall_subset_closedBall (by linarith only [hcap,hc'])).trans (hball' c hc.2)
  have hsize (i) (hi' : i ∈ I) := band_cube_small_window (t := t) (u := u) (y := y)
    (b := v i y) hc' hp' hB hv.2.1
    (show a = cappedRadius S (‖c‖/100) c / 16384 from rfl) (Finset.mem_filter.mp hi').2
    (show 0 < bandCutoff (d*M) from exp_pos _) hcut
  have hy : y ∈ ball (0:Plane) (1/4) := mem_ball_zero_iff.mpr
    (((hsize i₀ hi₀).2.trans (le_min_iff.mp hρℓ).2).trans_lt (by norm_num))
  have hgap' := hgap hs hp hstat hstable ha ha' hwin hv y (ball_subset_ball (by norm_num) hy)
  have hmem (i) (hi' : i ∈ I) : i ∈ bandAtoms S c e L ∧ X i ∈ S ∧
      bandCube p t u (X i) = bandCube p t u c := by
    obtain ⟨hi₀,hcube⟩ := Finset.mem_filter.mp hi'
    have h₀ := hv.2.2.1.mem_toFinset.mp hi₀
    exact ⟨h₀,((hv.2.2.2.2.2.2.1 i h₀).1.2.2 y (ball_subset_ball (by norm_num) hy)).1,hcube⟩
  have hscale (i) (hi' : i ∈ I) := hnear (t := t) (u := u) hc hcut (X i) (hmem i hi').2.1 (hmem i hi').2.2
  have hRc : 0 < R c := lt_of_lt_of_le (show 0 < bandCutoff (d*M) from exp_pos _) hcut
  constructor
  · intro i hi'
    obtain ⟨hi₀,hx,hcube⟩ := hmem i hi'
    obtain ⟨hn₀,hdist,_,hr₁,hr₂⟩ := hscale i hi'
    obtain ⟨hl,hy'⟩ := hsize i hi'
    change L*‖c‖/a ≤ ρ at hl
    change ‖y‖ ≤ ρ at hy'
    have hdx : ‖X i-c‖ ≤ a*ρ := by
      have hh := (div_le_iff₀ ha).mp hl
      rw [mul_comm ρ] at hh
      refine (band_cube_diameter hp' hc' hcube).trans (le_trans ?_ hh)
      apply mul_le_mul_of_nonneg_right _ hc'.le
      exact le_mul_of_one_le_left (by positivity) (by linarith only [hB])
    obtain ⟨_,_,w,b,hw,hb,hunit,hn⟩ := band_later_normal (R := ρ) hs ha hv hA.le hy hi₀
      (hgap'.1 0 hv.2.2.2.1 i hi₀) hdx
    have hslope : ‖D (v i) y‖ ≤ (54+2*A)*ρ := by
      apply (hgap'.2 i hi₀).trans
      linarith only [hy',mul_le_mul_of_nonneg_left hl hA.le,mul_pos hA (show 0 < ρ from hρ)]
    have htilt : ‖j w + b • e - e‖ < ξ := (band_cube_tilt_normal hv.1 hb hunit).trans_lt
      ((mul_le_mul_of_nonneg_left hw zero_le_two).trans_lt hAξ)
    refine ⟨hy,hx,hn₀,hdist,(pow_le_pow_left₀ (norm_nonneg _) hslope 2).trans hAξ',?_,?_,?_⟩
    · rcases hn with hn|hn
      · exact .inl (by rw [← hn];exact htilt)
      exact .inr (by rw [← hn];exact htilt)
    · change 3/4*R c ≤ R (X i) at hr₁
      linarith only [hr₁,hRc]
    change R (X i) ≤ 4/3*R c at hr₂
    linarith only [hr₂,hRc]
  intro r hr x
  obtain ⟨hr₀,hx,_⟩ := hmem r hr
  obtain ⟨hl,hy'⟩ := hsize r hr
  obtain ⟨w,b,τ,hw,hb,hunit,hn,h₀,hhit,hmono,hpair⟩ :=
    hactual hs hp hstat hstable ha ha' hwin hv hρ hl hε hq y hy hy' r hr₀
  refine ⟨w,b,τ,?_⟩
  intro n
  have hn' : ‖n‖ = 1 := by
    rcases hn with hn|hn <;> simp only [n,hn,norm_neg] <;> exact norm_gapBaseNormal hs hx
  have htilt : ‖n-e‖ < ξ := (band_cube_tilt_normal (j := j) hv.1 hb hunit).trans_lt
    ((mul_le_mul_of_nonneg_left hw zero_le_two).trans_lt hKξ)
  refine ⟨hn',htilt,hb,hunit,hn,h₀,hmono,hpair,fun i hi' => (hhit i hi').2,?_⟩
  intro i hi'
  obtain ⟨_,_,hs₀,hi₁,hi₂⟩ := hscale i hi'
  obtain ⟨_,_,_,hr₁,hr₂⟩ := hscale r hr
  have hs₁ : 16384*a/2 ≤ cappedRadius S (‖X i‖/100) (X i) := by
    unfold a
    rw [mul_div_cancel₀ _ (by norm_num : (16384:ℝ) ≠ 0)]
    exact hs₀
  change 3/4*R c ≤ R x at hr₁
  change R x ≤ 4/3*R c at hr₂
  change 3/4*R c ≤ R (X i) at hi₁
  change R (X i) ≤ 4/3*R c at hi₂
  exact ⟨by linarith only [hr₂,hi₁,hRc],by linarith only [hi₂,hr₁,hRc],
    band_cube_tilt_shift ha (hε.trans (le_min_iff.mp hρℓ).1) hw (hhit i (hmem i hi').1).1 hs₁⟩

end RemovableSingularityLean.Weights
