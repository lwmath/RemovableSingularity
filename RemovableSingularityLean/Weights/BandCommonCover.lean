/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandCommonList
public import RemovableSingularityLean.Weights.BandCentralLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common graphs cover the surface in the cube

§6. Choose the enlarged list at a fixed multiple of the
intermediate scale. Use the intrinsic return estimate to cover each
point by a graph on the same quarter disk, including points near faces.
-/

public section

namespace RemovableSingularityLean.Weights

open Metric Set OneSidedCurvature LocalGeometry RemovalCriteria Filter
open scoped RealInnerProductSpace Topology ENNReal
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "D" => fderiv ℝ

variable {S : Set E3} {c e : E3} {a : ℝ} {i j : Plane →ₗᵢ[ℝ] E3}

theorem band_common_cover (hs : embedded_surface S) (hp : proper_in S P₀)
    (h : bandNeighbors S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℝ}, 0 < d → ∀ A : ℝ, 0 < A → ∀ᶠ M : ℝ in atTop,
    ∀ c ∈ S ∩ initialBand M (-1),
      bandCutoff (d*M) ≤ relativeCurvatureRadius S c →
      let e := gapBaseNormal S c c
      let a := cappedRadius S (‖c‖/100) c / 16384
      let b := A * bandIntermediate (d*M)
      let T := 8*C*b
      ∃ (j : Plane →ₗᵢ[ℝ] E3) (u : ℝ → Plane → ℝ),
        bandCommonList S c e a T j u ∧ T * ‖c‖ ≤ a / 16 ∧
        ∀ y ∈ S, ‖y-c‖ ≤ b*‖c‖ → ∃ t ∈ bandAtoms S c e T, |t| ≤ T/8 ∧
          ∃ z ∈ ball (0:Plane) (1/4), c + a • (j z + u t z • e) = y := by
  obtain ⟨C,hC,H⟩ := band_central_return hs hp h
  obtain ⟨C',K,_,_,hlift⟩ := h
  refine ⟨C,hC,?_⟩
  intro d hd A hA
  filter_upwards [H hd A hA,hlift d hd (8*C*A) 1 zero_lt_one,
    tube_ambient_separation (by norm_num : (1/1000:ℝ) < 1/20) hd (8*C*A)
      (by norm_num : (0:ℝ) < 1/262144),
    initial_small (by norm_num : (0:ℝ) < 1/2) (-1)] with M hm hl hsep hh
  intro c hc hcut e a b T
  have hr := hc.2.1
  let s := cappedRadius S (‖c‖/100) c
  have hs₀ : 0 < s := cappedRadius_pos hs (by positivity : 0 < ‖c‖/100) hc.1
  have ha : 0 < a := div_pos hs₀ (by norm_num)
  have hc' : c ∈ S ∩ initialBand M 0 :=
    ⟨hc.1,hr,by linarith only [hc.2.2.1],by linarith only [hc.2.2.2]⟩
  have hL : 0 < bandCutoff (d*M) := Real.exp_pos _
  have hs' : s ≤ ‖c‖/100 := cappedRadius_le_cap (by positivity) S c
  have hb : closedBall c s ⊆ P₀ := by
    intro w hw
    have hw' := (mem_closedBall.mp hw).trans hs'
    rw [dist_eq_norm] at hw'
    refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
    · linarith only [norm_le_norm_sub_add w c,hw',(hh c hc.2).2.2]
    intro h₀
    rw [show w = 0 from h₀,zero_sub,norm_neg] at hw'
    linarith only [hr,hw']
  have heq : T = 8*C*A*bandIntermediate (d*M) := by unfold T b;ring
  have hT : 0 < T := by
    have hC' := zero_lt_one.trans_le hC
    rw [heq,band_intermediate]
    positivity
  have hsmall : T * ‖c‖ ≤ a/16 := by
    rw [heq]
    have H' : bandCutoff (d*M) / 80 ≤ s / ‖c‖ :=
      le_trans (by linarith only [hL]) hcut
    exact (hsep hr H').trans_eq (by unfold s a;ring)
  have hfixed := (hl c hc').2
    (show bandCutoff (d*M)/20 ≤ relativeCurvatureRadius S c by linarith only [hL,hcut])
  obtain ⟨j,u,hu⟩ := band_common_list hs hp hc.1 hr hb
    (by linarith only [hs',(hh c hc.2).2.2] : s ≤ 1) hT hsmall
    (show ∀ n : E3, n = e ∨ n = -e → ∀ t : ℝ, 0 < t → t ≤ T * ‖c‖ →
      c + t • n ∈ S → tubeFixedHeight S c n a t C' K 1 by rw [heq];exact hfixed)
  refine ⟨j,u,hu,hsmall,?_⟩
  intro y hy hnear
  obtain ⟨z,hz,hstep,hdist⟩ := hm c hc hb hcut y hy hnear
  have hnear' : ‖y-c‖ ≤ T/(8*C)*‖c‖ := by
    have hC' := zero_lt_one.trans_le hC
    rw [show T/(8*C) = b by unfold T;field_simp]
    exact hnear
  obtain ⟨hshort,hsm⟩ := band_central_size hC hT hr hnear'
  have hstep' : z = c ∨ tubeNormalStep S (T/8*‖c‖) c z := by
    rcases hstep with h|⟨m,hm,t,ht,hz'⟩
    · exact Or.inl h
    exact Or.inr ⟨m,hm,t,⟨ht.1,ht.2.trans hshort⟩,hz'⟩
  obtain ⟨t,ht,ht',htz⟩ := band_central_label (n := fun _ => e)
    hs hc.1 hr hT (Or.inl rfl) hz hstep'
  refine ⟨t,ht,ht',?_⟩
  obtain ⟨hn,hj,_,_,_,_,hv,_⟩ := hu
  obtain ⟨hg,hg0,_⟩ := hv t ht
  apply tube_band_core ha (by norm_num : (0:ℝ) < 1/4) (by norm_num) hn hj hg y
  change intrinsicEDist S (c + a • (j 0 + u t 0 • e)) y < _
  rw [map_zero,zero_add,smul_smul,hg0,mul_div_cancel₀ _ ha.ne']
  change intrinsicEDist S (bandPoint c e t) y < _
  rw [htz,intrinsicEDist_comm]
  exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by linarith only [hsm,hsmall,ha]))

end RemovableSingularityLean.Weights
