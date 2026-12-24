/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeJetTransfer
public import RemovableSingularityLean.OneSidedCurvature.TubeAligned
public import RemovableSingularityLean.OneSidedCurvature.TubeJetCompare
import RemovableSingularityLean.OneSidedCurvature.TubeHeightJet
import RemovableSingularityLean.OneSidedCurvature.TubeJetBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The divergence bound for the height flux

§4. Freeze the height gradient and its derivative along
the vertical line. The first variation density at the foot of the
line vanishes by stationarity of the reference graph. Move along the
product chord in position and the aligned normal.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry FiniteGenus RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff Manifold

local notation "B" => ball (0 : E3) 1
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : E3 → E3 → ℝ} {S U : Set E3} {l : ℝ} {x : E3}
    (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z))

include hl hb hf in
private theorem tube_density_eq {h : E3 → ℝ} (hx : x ∈ B) (hc : ContDiffAt ℝ 2 h x)
    (hv : 1 ≤ ‖gradient h x‖) (n : E3) :
    tubeJet F (gradient h x) (fderiv ℝ (gradient h) x) (x,n) =
      firstVariationDensity F (tubeDirection F h) x n := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hv)
  have he := NormedSpace.norm_normalize hn
  exact tube_jet_eq hc ((tube_generator_smooth hn (hl.trans_le (hb x hx _ he)).ne'
    (hf x hx _ (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)))).differentiableAt (by decide)) n

theorem tube_div_bound_uniform {l M R : ℝ} (hl : 0 < l) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      tubeChordBounds F R →
    ∀ {S U : Set E3} {e x n : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → x ∈ S →
      x ∈ U → x + (-h x) • e ∈ U → euclideanUnitNormal S x n →
      |firstVariationDensity F (tubeDirection F h) x n| ≤ C * (tubeTilt S e w x + |h x|) := by
  obtain ⟨C,hC,hbound⟩ := tube_jet_compare_uniform hl hM hR
  refine ⟨2 * C,by positivity,?_⟩
  intro F hb hh hf hjet S U e x n w h ho hu he hw hd hm hstat hs hx hxU hyU hn
  let y := x + (-h x) • e
  let N := leafNormal h x
  let L := fderiv ℝ (gradient h) x
  have hB : U ⊆ B := hu.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨hc,hv,hL,htrans⟩ := tube_height_jet he hw hd hm hxU
  obtain ⟨hc',hv',_,_⟩ := tube_height_jet he hw hd hm hyU
  obtain ⟨hg,hg'⟩ := htrans (-h x)
  obtain ⟨m,hsign,hmu,ha,hclose⟩ := tube_aligned_normal hs hx hn he
    (hc.differentiableAt (by decide))
  have hN : ‖N‖ = 1 := NormedSpace.norm_normalize
    (norm_pos_iff.mp (zero_lt_one.trans_le hv.1))
  have hpar : firstVariationDensity F (tubeDirection F h) x m =
      firstVariationDensity F (tubeDirection F h) x n := by
    rcases hsign with hm'|hm'
    · rw [hm']
    rw [hm']
    refine firstVariationDensity_neg_normal ?_ _ _
    filter_upwards [isOpen_ball.mem_nhds (hB hxU)] with z hz
    exact fun a => by simpa using hh z hz a (-1)
  have hz : h y = 0 := (graphHeight_translate he w x (-h x)).trans (add_neg_cancel _)
  have href := (tube_reference_zero hl hb hh (fun z hz' v hne =>
    (hf z hz' v hne).of_le (by decide)) ho he hw hd hstat hyU (hB hyU) hz).2
  have heq : tubeJet F (gradient h x) L (y,N) = 0 := by
    have hNy : leafNormal h y = N := congrArg NormedSpace.normalize hg
    have H := (tube_density_eq hl hb hf (hB hyU) hc' hv'.1 (leafNormal h y)).trans href
    rw [hg,hg',hNy] at H
    exact H
  have htest := hbound hb hh hf hjet hv hL (hu hxU) (hu hyU) hmu hN ha
  have hdist : ‖x - y‖ = |h x| := by
    rw [norm_sub_rev,show y - x = (-h x) • e by unfold y; abel,
      norm_smul,he,mul_one,Real.norm_eq_abs,abs_neg]
  have hleft := tube_density_eq hl hb hf (hB hxU) hc hv.1 m
  rw [hleft,hpar,heq,sub_zero,hdist] at htest
  refine htest.trans ?_
  rw [mul_comm 2 C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hnn : 0 ≤ tubeTilt S e w x := div_nonneg (norm_nonneg _) (norm_nonneg _)
  exact max_le (by linarith only [hnn,abs_nonneg (h x)])
    (by linarith only [hclose,abs_nonneg (h x)])

include hl hb hh hf in
theorem tube_div_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S U : Set E3} {e x n : E3} {w : E3 → ℝ},
      let h := graphHeight e w
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ M) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → x ∈ S →
      x ∈ U → x + (-h x) • e ∈ U → euclideanUnitNormal S x n →
      |firstVariationDensity F (tubeDirection F h) x n| ≤ C * (tubeTilt S e w x + |h x|) := by
  obtain ⟨R,hR,hjet⟩ := tube_chord_bounds_exists hf
  obtain ⟨C,hC,h⟩ := tube_div_bound_uniform hl hM hR
  exact ⟨C,hC,h hb hh hf hjet⟩

end RemovableSingularityLean.OneSidedCurvature
