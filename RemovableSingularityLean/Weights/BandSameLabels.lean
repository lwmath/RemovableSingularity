/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonGap
public import RemovableSingularityLean.Weights.BandCommonFlip
public import RemovableSingularityLean.Weights.BandSameFrame
public import RemovableSingularityLean.Weights.BandSheetBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Same-base logarithmic estimate for the actual count

§6. Reverse the local normal on the
negative side. Both physical heights, the ordered graphs and their
tangential derivatives use this one choice of sign.
-/

public section

namespace RemovableSingularityLean.Weights

open OneSidedCurvature

open Bundle Set Metric Filter Manifold MeasureTheory LocalGeometry RemovalCriteria
open scoped Topology RealInnerProductSpace ContDiff Manifold InnerProductSpace ENNReal Bundle

local notation "I₃" => 𝓘(ℝ, E3)
local notation "B" => ball (0:E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  {φ : OpenPartialHomeomorph N E3} {G : (x : N) → TangentSpace I₃ x → ℝ}

local notation "D" => fderiv ℝ


local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)

private theorem band_oriented_hits {S : Set E3} {x : E3} {p n : E3 → E3}
    {M : ℝ} {δ : ℕ → ℝ} {i : ℕ} {s : Finset ℝ} {a : ℝ → E3 → ℝ}
    (hf : bandFrame S M δ i x p n s a) {v w : ℝ} (hv : v ∈ s) (hw : w ∈ s)
    (hside : 0 < v*w) :
    ∃ m : E3 → E3, DifferentiableAt ℝ m x ∧
      (∀ᶠ z in 𝓝 x, gapBaseNormal S (p z) (p z) = m z ∨ gapBaseNormal S (p z) (p z) = -m z) ∧
      (∀ᶠ z in 𝓝 x, p z + bandHeight p a v z • m z ∈ S) ∧
      (∀ᶠ z in 𝓝 x, p z + bandHeight p a w z • m z ∈ S) := by
  obtain ⟨_,_,_,_,_,hn,hsg,_,_,ha,_,hc,_⟩ := hf
  have H (t) (ht : t ∈ s) (ht' : 0 < t) :
      ∀ᶠ z in 𝓝 x, p z + bandHeight p a t z • n z ∈ S := by
    have h := (hc t ht).1.continuousAt.eventually (lt_mem_nhds
      (show 0 < a t x by rwa [ha t ht]))
    filter_upwards [h,(hc t ht).2.2.1] with z hz hm
    rw [bandHeight,abs_of_pos hz]
    exact hm
  have H' (t) (ht : t ∈ s) (ht' : t < 0) :
      ∀ᶠ z in 𝓝 x, p z + bandHeight p a t z • (-n) z ∈ S := by
    have h := (hc t ht).1.continuousAt.eventually (gt_mem_nhds
      (show a t x < 0 by rwa [ha t ht]))
    filter_upwards [h,(hc t ht).2.2.1] with z hz hm
    rw [bandHeight,abs_of_neg hz,neg_mul,Pi.neg_apply,neg_smul,smul_neg,neg_neg]
    exact hm
  rcases (mul_pos_iff.mp hside) with h|h
  · exact ⟨n,hn.differentiableAt one_ne_zero,hsg,H v hv h.1,H w hw h.2⟩
  refine ⟨-n,(hn.differentiableAt one_ne_zero).neg,?_,H' v hv h.1,H' w hw h.2⟩
  filter_upwards [hsg] with z hz
  simpa only [Pi.neg_apply,neg_neg] using hz.symm

theorem band_same_labels (he : φ ∈ IsManifold.maximalAtlas I₃ ∞ N)
    (hG : elliptic_integrand G) {k : Set E3} (hk : IsCompact k) (hsub : k ⊆ φ.target)
    {S : Set E3} (hball : ∀ᶠ M : ℝ in atTop, ∀ x ∈ initialBand M 0,
      closedBall x (‖x‖/20) ⊆ P₀ ∩ k)
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hstat : stationary (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hstable : stable (fun y n => chartIntegrand φ G (y,n)) S P₀)
    (hc : bandNeighbors S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℕ → ℝ}, (∀ i, 0 < δ i) → ∀ N : ℕ,
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range N, ∀ x ∈ countDomain S M δ (i+1),
    ∀ p n s a, bandFrame S M δ i x p n s a → ∀ v ∈ s, ∀ w ∈ s,
    0 < v*w → |v| < |w| →
      relativeCurvatureRadius S x *
        ‖bandRaise x (bandHeightForm p a x w) - bandRaise x (bandHeightForm p a x v)‖ ≤
      C * min 1 |Real.log (|v| / |w|)| := by
  obtain ⟨C,hC,hgap⟩ := band_common_gap (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hG hk hsub
  obtain ⟨B',K,_,_,H⟩ := hc
  refine ⟨81920*C,by positivity,?_⟩
  intro δ hd N
  refine (Finset.eventually_all _).mpr ?_
  intro i _
  let d := δ (i+1)
  have hd' : 0 < d := hd _
  filter_upwards [H d hd' 1 1 zero_lt_one,band_length_small hd',hball,
    tube_ambient_separation (by norm_num : (1/1000:ℝ) < 1/20) hd' 1
      (by norm_num : (0:ℝ) < 1/262144),initial_small (by norm_num : (0:ℝ) < 1/2) 0]
    with M hm hT hb hsep hh
  intro x hx p n s a hf v hv w hw hside hlt
  have hx' := count_band_subset _ _ hx.1.2
  have hr := hx.1.2.1
  let r := cappedRadius S (‖x‖/100) x
  let b := r/16384
  let T := bandLength (d*M)
  have hr' : 0 < r := cappedRadius_pos hs (by positivity : 0 < ‖x‖/100) hx.1.1
  have hb' : 0 < b := div_pos hr' (by norm_num)
  have hr₁ : r ≤ ‖x‖/100 := cappedRadius_le_cap (by positivity) S x
  have hr₂ : r ≤ 1 := by linarith only [hr₁,(hh x hx').2.2]
  have hcut := hx.2.resolve_left (by omega)
  have hL : 0 < bandCutoff (d*M) := Real.exp_pos _
  have hcut' : bandCutoff (d*M)/20 ≤ relativeCurvatureRadius S x := by
    change bandCutoff (d*M) / 10 < _ at hcut
    linarith only [hcut,hL]
  have hs₀ : T*‖x‖ ≤ b/16 := by
    have h₀ : bandCutoff (d*M)/80 ≤ r/‖x‖ := le_trans (by linarith only [hL]) hcut'
    refine (mul_le_mul_of_nonneg_right hT.2 hr.le).trans ?_
    have h := hsep hr h₀
    rw [one_mul] at h
    exact h.trans_eq (by unfold b;ring)
  have hsub' : closedBall x r ⊆ P₀ ∩ k :=
    (closedBall_subset_closedBall (by linarith only [hr₁,hr])).trans (hb x hx')
  obtain ⟨j,u,hu⟩ := band_common_list (C := B') (K := K) (ε := 1)
    hs hp hx.1.1 hr (hsub'.trans inter_subset_left) hr₂ (Real.exp_pos _) hs₀
    (fun e he t ht ht' hmem => (hm x ⟨hx.1.1,hx'⟩).2 hcut' e he t ht
      (ht'.trans (mul_le_mul_of_nonneg_right (by rw [one_mul]; exact hT.2) hr.le)) hmem)
  obtain ⟨m,hm',hm₀,hv',hw'⟩ := band_oriented_hits hf hv hw hside
  have hor := hm₀.self_of_nhds
  rw [hf.1] at hor
  obtain ⟨U,hU⟩ : ∃ U, bandCommonList S x (m x) b T j U := by
    rcases hor with h|h
    · exact ⟨u,by rw [← h];exact hu⟩
    rw [show m x = -gapBaseNormal S x x by rw [h,neg_neg]]
    exact ⟨_,band_common_flip hs hb' hu⟩
  have hb₁ : 2*b ≤ r := by unfold b;linarith
  have hgap' := (hgap hs hp hstat hstable hb' (hb₁.trans hr₂)
    ((closedBall_subset_closedBall hb₁).trans hsub') hU 0 (mem_ball_self (by norm_num))).1
  obtain ⟨hpx,_,hmem,_,hdp,_,_,_,hlabels,ha,_⟩ := id hf
  have hv₀ := left_ne_zero_of_mul hside.ne'
  have hw₀ := right_ne_zero_of_mul hside.ne'
  exact band_same_frame (g := bandHeight p a v) (h := bandHeight p a w) (s := |v|) (t := |w|)
    hs hx.1.1 hr rfl hpx hmem hdp hm' hm₀
    (band_height_tangent hf hr hv hv₀ (m x)).2.1 (by rw [bandHeight,ha v hv,hpx]) hv'
    (band_height_tangent hf hr hw hw₀ (m x)).2.1 (by rw [bandHeight,ha w hw,hpx]) hw'
    (abs_pos.mpr hv₀) hlt ((hlabels _).mp hw).1 hU hC.le hgap'

end RemovableSingularityLean.Weights
