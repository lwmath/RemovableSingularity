/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeField
public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import RemovableSingularityLean.OneSidedCurvature.TubeFluxSize
import RemovableSingularityLean.OneSidedCurvature.TubeFluxJet
import RemovableSingularityLean.OneSidedCurvature.HigherLogGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Height flux against the height and cutoff differentials

§4. The flux is independent of the sign of the unit normal.
Its tangency permits the use of the projected gradient for each test.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

theorem tube_low_flux {l L : ℝ} (hl : 0 < l) (hL : 0 < L) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n ∧ F x n ≤ L) →
      (∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) →
      (∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) →
      (∀ x ∈ ball (0 : E3) 1, ∀ z, ‖z‖ = 1 → ∀ v, ⟪z,v⟫ = 0 →
        l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F x)) z v v) →
      tubeChordBounds F J₀ →
    ∀ {S : Set E3} {w : E3 → ℝ} {e x n : E3},
      embedded_surface S → x ∈ S → x ∈ closedBall 0 (1 / 2) → euclideanUnitNormal S x n →
      ‖e‖ = 1 → (∀ y ∈ S, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ S, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      let h := graphHeight e w
      let W := tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) n
      c * tubeTilt S e w x ^ 2 ≤ fderiv ℝ h x W ∧
      ∀ ζ : E3 → ℝ, DifferentiableAt ℝ ζ x →
        |fderiv ℝ ζ x W| ≤ C * tubeTilt S e w x * ‖gapBaseGradient S ζ x‖ := by
  obtain ⟨C,hC,hsize⟩ := tube_flux_size_uniform hl hJ₀
  refine ⟨min ((l / 2) ^ 2 / 2) ((l / 2) / L) / L,C,by positivity,hC,?_⟩
  intro F hb hh hf ht hjet S w e x n hs hx hxb hn he hw hd h W
  have hb' (y) (hy : y ∈ ball (0 : E3) 1) v hv := (hb y hy v hv).1
  have hxo : x ∈ ball (0 : E3) 1 := closedBall_subset_ball (by norm_num) hxb
  have hc (z : E3) (hz : z ≠ 0) : ContDiffAt ℝ 2 (F x) z :=
    ((hf x hxo z hz).comp (f := fun a => (x,a)) z
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)
  have dh : DifferentiableAt ℝ (graphHeight e w) x :=
    (graphHeight_jet_bounds he (hw x hx) (hd x hx) le_rfl).1.differentiableAt (by decide)
  obtain ⟨g,hg⟩ := hs x hx
  obtain ⟨_,hm,_,hr⟩ := (gap_local_normal_eventually hg).self_of_nhds
  obtain ⟨hn,f,hf',hfo⟩ := hn
  have heq : n = gapLocalNormal g x ∨ n = -gapLocalNormal g x := by
    have hg' : defines_surface_at 1 g S x := ⟨hg.1.of_le (by norm_num),hg.2⟩
    apply hg'.normal_eq_or_eq_neg hf' hx (ν := gapLocalNormal g x) (η := n)
    · exact norm_tangentSpace_vectorSpace.trans hm
    · exact norm_tangentSpace_vectorSpace.trans hn
    · rw [mfderiv_eq_fderiv]
      exact fun v => (hr v).mp
    · rw [mfderiv_eq_fderiv]
      exact hfo
  let V := tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) (gapLocalNormal g x)
  have hWV : W = V := by
    unfold W V
    rcases heq with heq | heq
    · rw [heq]
    · rw [heq,tube_flux_neg (hh x hxo)]
  obtain ⟨_,hz,hco⟩ := tube_flux_coercive hl (hh x hxo) hc (hb x hxo) (ht x hxo)
    hs hx hg he dh
  have hpair (ζ : E3 → ℝ) (hζ : DifferentiableAt ℝ ζ x) :
      fderiv ℝ ζ x V = ⟪V,gapBaseGradient S ζ x⟫ := by
    have hzero : ⟪V,gapLocalNormal g x⟫ = 0 := hz
    rw [higher_gradient_local hs hx hg hζ,inner_sub_right,real_inner_smul_right,
      hzero,mul_zero,sub_zero,real_inner_comm,inner_gradient_left]
  rw [hWV,hpair h dh]
  refine ⟨hco,?_⟩
  intro ζ hζ
  rw [hpair ζ hζ]
  exact (abs_real_inner_le_norm V _).trans
    (mul_le_mul_of_nonneg_right (hsize hb' hh hf hjet hs hx hxb hg he hw hd) (norm_nonneg _))

end RemovableSingularityLean.OneSidedCurvature
