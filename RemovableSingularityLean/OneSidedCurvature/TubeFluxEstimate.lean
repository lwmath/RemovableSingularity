/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeTaylor
public import RemovableSingularityLean.OneSidedCurvature.TubeFluxBound
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Positivity

/-!
# Height flux compared to the anisotropic gradient

§4. Choose the closer sign only for Taylor expansion.
Both the flux and the fibre Hessian are independent of this sign.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric LocalGeometry InnerProductSpace RemovalCriteria
open scoped RealInnerProductSpace ContDiff

theorem tube_hessian_even {F : E3 → E3 → ℝ} {x : E3}
    (hh : ∀ z (t : ℝ), F x (t • z) = |t| * F x z) (n : E3) :
    joP F (x,-n) = joP F (x,n) := by
  have he (z : E3) : F x (-z) = F x z := by simpa using hh z (-1)
  have hd (z : E3) : fderiv ℝ (F x) (-z) = -fderiv ℝ (F x) z := by
    have h := fderiv_comp_smul (f := F x) (x := z) (-1 : ℝ)
    simp only [neg_one_smul,he] at h
    rw [h,neg_neg]
  have h := fderiv_comp_smul (f := fderiv ℝ (F x)) (x := n) (-1 : ℝ)
  simp only [neg_one_smul,hd,fderiv_fun_neg] at h
  exact neg_injective h.symm

theorem tube_flux_estimate_uniform {l : ℝ} (hl : 0 < l) {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n) →
      (∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z) →
      (∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) →
      tubeChordBounds F J₀ → ∀ {S : Set E3} {g w : E3 → ℝ} {e x : E3},
      embedded_surface S → x ∈ S → x ∈ closedBall 0 (1 / 2) → defines_surface_at 2 g S x →
      ‖e‖ = 1 → ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e) → ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1 →
      let h := graphHeight e w
      let n := gapLocalNormal g x
      let W := tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) n
      ‖W - (toDual ℝ E3).symm (joP F (x,n) (gapBaseGradient S h x))‖ ≤
        C * tubeTilt S e w x ^ 2 := by
  obtain ⟨C,hC,hbound⟩ := tube_flux_bound_uniform hl hJ₀
  refine ⟨2 * C,by positivity,?_⟩
  intro F hb hh hf hjet S g w e x hs hx hx' hg he hw hd h n W
  let N := leafNormal h x
  let r := ‖gradient h x‖
  have hx₀ : x ∈ ball (0 : E3) 1 := closedBall_subset_ball (by norm_num) hx'
  obtain ⟨hc,hr,_⟩ := graphHeight_jet_bounds he hw hd le_rfl
  have hr' : r ∈ Icc (0 : ℝ) 2 := ⟨norm_nonneg _,((toDual ℝ E3).symm.norm_map _).trans_le hr⟩
  have hdiff := hc.differentiableAt (by decide)
  obtain ⟨_,_,_,hN,ha⟩ := graph_height_reference_normal he hdiff
  obtain ⟨_,hn,_,ho⟩ := (gap_local_normal_eventually hg).self_of_nhds
  have htilt := (tubeTilt_eq_normal hs hx hg hn (fun v => (ho v).mp) hdiff).1
  have hp (m : E3) (hm : ‖m‖ = 1) (hm' : 0 ≤ ⟪m,N⟫) :=
    tube_taylor (hf x hx₀ m (norm_ne_zero_iff.mp (hm.trans_ne one_ne_zero))) (hh x hx₀)
      (hl.trans_le (hb x hx₀ m hm)) hm hN hm' hC (hbound hb hh hf hjet x hx' r hr' m hm)
  rw [higher_gradient_local hs hx hg hdiff,htilt]
  change ‖tubeFlux (F x) r N n - (toDual ℝ E3).symm
    (joP F (x,n) (gradient h x - ⟪n,gradient h x⟫ • n))‖ ≤
    2 * C * ‖N - ⟪n,N⟫ • n‖ ^ 2
  rw [show gradient h x = r • N from ha]
  rcases le_total 0 ⟪n,N⟫ with hsign|hsign
  · exact hp n hn hsign
  have hj := hp (-n) ((norm_neg n).trans hn) (by rwa [inner_neg_left,neg_nonneg])
  simpa only [tube_flux_neg (hh x hx₀),tube_hessian_even (hh x hx₀),inner_neg_left,
    neg_smul,smul_neg,neg_neg] using hj

theorem tube_flux_estimate {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ x ∈ ball (0 : E3) 1, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n)
    (hh : ∀ x ∈ ball (0 : E3) 1, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ ball (0 : E3) 1, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (x,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set E3} {g w : E3 → ℝ} {e x : E3},
      embedded_surface S → x ∈ S → x ∈ closedBall 0 (1 / 2) → defines_surface_at 2 g S x →
      ‖e‖ = 1 → ContDiffAt ℝ 2 w (x - ⟪e,x⟫ • e) → ‖fderiv ℝ w (x - ⟪e,x⟫ • e)‖ ≤ 1 →
      let h := graphHeight e w
      let n := gapLocalNormal g x
      let W := tubeFlux (F x) ‖gradient h x‖ (leafNormal h x) n
      ‖W - (toDual ℝ E3).symm (joP F (x,n) (gapBaseGradient S h x))‖ ≤
        C * tubeTilt S e w x ^ 2 := by
  obtain ⟨J₀,hJ₀,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_flux_estimate_uniform hl hJ₀
  exact ⟨C,hC,h hb hh hf hjet⟩

end RemovableSingularityLean.OneSidedCurvature
