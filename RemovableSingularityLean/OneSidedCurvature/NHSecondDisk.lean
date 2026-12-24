/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHRegular
public import RemovableSingularityLean.LocalGeometry.NHWeakRuleBase
import RemovableSingularityLean.OneSidedCurvature.NHSecondEntry
import RemovableSingularityLean.LocalGeometry.NHWeakField
import RemovableSingularityLean.LocalGeometry.NHOffset
import RemovableSingularityLean.LocalGeometry.NHShiftMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-!
# The weak Hessian of the signed normal height

§2. Work on an intermediate open disk to obtain
classical first derivatives on the closure of the final disk. Apply the
offset estimate to the actual displacement of the chosen intersection.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open LocalGeometry

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ

private theorem nh_point_of_control {ρ R H K b p γ : ℝ} {u v t : E → ℝ}
    (hρR : ρ < R) (hR : R < 1) (hH : 0 < H) (hK : 0 < K) (hb : 0 < b)
    (hu : ∀ x ∈ ball 0 1, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ ball 0 1, ContDiffAt ℝ 2 v x)
    (hs : ∀ x ∈ ball 0 1, ‖D v x‖ ≤ 1/4) (hc : nhControl u v t ρ R p γ K b) :
    let N := fun x => graphNormalHorizontal (D u x)
    let a := fun x => graphNormalVertical (D u x)
    (∀ x ∈ ball 0 R, ContDiffAt ℝ 1 N x ∧ ContDiffAt ℝ 1 a x) →
    nhBound (ball 0 R) γ H (D N) → nhBound (ball 0 R) γ H (D a) →
    nhBound (ball 0 R) γ H (D (D v)) →
    ∀ x ∈ ball 0 ρ, nhPoint u v t N a H K b x := by
  intro N a hna hdn hda hh x hx
  obtain ⟨hcross,hw,ht,hdt,_,hg,hl,_⟩ := hc
  obtain ⟨htx,hz,_,hdiv,_⟩ := hcross x hx
  have hsub : ball (0 : E) R ⊆ ball 0 1 := ball_subset_ball hR.le
  have hxR := ball_subset_ball hρR.le hx
  have hux := hu x (hsub hxR)
  have hvx := hv x (hsub hxR)
  refine ⟨hux,hvx,hv _ (hsub hz),htx,(hna x hxR).1,(hna x hxR).2,
    (nh_normal_bounds _).1,hdn.1 x hxR,hda.1 x hxR,hh.1 _ hz,
    (hs _ (hsub hz)).trans (by norm_num),?_,hdiv,?_,ht.1 x hx,hdt.1 x hx,?_⟩
  · have hshift := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := D v) (fun y hy => ((hv y (hsub hy)).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero) hh.1 hxR hz
    rw [add_sub_cancel_left] at hshift
    have hgap := (hw.1 x hx).2
    rw [((hvx.differentiableAt (by decide)).hasFDerivAt.sub
      (hux.differentiableAt (by decide)).hasFDerivAt).fderiv] at hgap
    rw [add_mul, mul_assoc]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (D v x) _).trans
      (add_le_add (hshift.trans (mul_le_mul_of_nonneg_left (hg x hx) hH.le)) hgap)
  · refine norm_fderiv_le_of_lip' ℝ (mul_pos hK hb).le ?_
    filter_upwards [isOpen_ball.eventually_mem hx] with y hy
    simpa only [dist_eq_norm] using hl y hy x hx
  · exact (isOpen_ball.eventually_mem hx).mono fun y hy => (hcross y hy).2.2.1

/-- On the same intersection as the first-order estimates, all four
weak Hessian entries have Lᵖ norm bounded linearly in the central height.
The first index labels the component of the gradient. -/
theorem nh_second_disk {l L r ρ R p γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hR : R < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ K J δ : ℝ, 0 < K ∧ 0 < J ∧ 0 < δ ∧ δ ≤ 1 ∧ K*δ ≤ 1/2 ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (T : ℝ) (i : E →ₗᵢ[ℝ] E3) (u v : E → ℝ),
      0 < T → T ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n T i (1/4) u → dt_solution F q n T i (1/4) v →
      ((∀ y ∈ ball 0 1, u y < v y) ∨ ∀ y ∈ ball 0 1, v y < u y) →
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : E) 1 →
      u 0 + s * graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ δ → 0 < |s| ∧ ∃ t : E → ℝ, t 0 = s ∧ nhControl u v t ρ R p γ K |s| ∧
      ∀ k j : Fin 2, ∃ Z : E → ℝ,
        nhWeakDisk r (ENNReal.ofReal p) (e j) (fun x => D t x (e k)) Z ∧
        lpNorm Z (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ≤ J*|s| := by
  have hrR := hrρ.trans hρR
  obtain ⟨K,d,hK,hd,hd',hkd,hreg⟩ := nh_regular hl hL (hr.trans hrρ) hρR hR hp hγ hγ'
  obtain ⟨H,hH,hfield⟩ := nh_field hl hL (hr.trans hrR) hR hγ hγ'
  obtain ⟨A,_,hweak⟩ := nh_weak_field hl hL hr (hrR.trans hR) hp
  obtain ⟨B,d',_,hd₁,hoff⟩ := nh_offset hl hL hr hrR hR hp hK
  let M := max K (max A B)
  have hkm : K ≤ M := le_max_left ..
  have ham : A ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hbm : B ≤ M := (le_max_right ..).trans (le_max_right ..)
  have hq := ENNReal.one_le_ofReal.mpr hp.le
  obtain ⟨J,hJ,hentry⟩ := nh_second_entry hr hq ENNReal.ofReal_ne_top hH hK (hK.trans_le hkm)
  have hδ : min d d' ≤ d := min_le_left ..
  refine ⟨K,J,min d d',hK,hJ,lt_min hd hd₁,hδ.trans hd',
    (mul_le_mul_of_nonneg_left hδ hK.le).trans hkd,?_⟩
  intro F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho s hz he hs
  have hsd := hs.trans hδ
  obtain ⟨hb,t,ht₀,hc⟩ := hreg F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho s hz he hsd
  refine ⟨hb,t,ht₀,hc,?_⟩
  let N := fun x => graphNormalHorizontal (D u x)
  let a := fun x => graphNormalVertical (D u x)
  let g := fun x => t x • N x
  have hsmall := (mul_le_mul_of_nonneg_left hsd hK.le).trans hkd
  obtain ⟨hna,_,_,hdn,hda,_⟩ := hfield F hh hf hU hell q n T i u ht ht' hn hi hu
  have hhv := (hfield F hh hf hU hell q n T i v ht ht' hn hi hv).2.2.2.2.2
  have hpoint := nh_point_of_control hρR hR hH hK hb hu.1 hv.1 hv.2.1 hc hna hdn hda hhv
  have hsub : ball (0 : E) r ⊆ ball 0 ρ := ball_subset_ball hrρ.le
  obtain ⟨hc₀,hw,_,_,_,hg,hgl,_⟩ := hc
  have hbil := nh_shift_bilip (g := g) (U := ball 0 r) hsmall
    (fun x hx y hy => hgl x (hsub hx) y (hsub hy)) (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul] at hbil
  obtain ⟨hX,hX'⟩ := hoff F hh hf hU hell q n T i v ht ht' hn hi hv g |s| hb
    (hs.trans (min_le_right ..)) (fun x hx => ⟨(hc₀ x (hsub hx)).2.1,hg x (hsub hx)⟩)
    hbil.1 hbil.2
  obtain ⟨G,W,hGW⟩ := hweak F hh hf hU hell q n T i u ht ht' hn hi hu
  intro k j
  obtain ⟨hG,hW,hG',hW',hw'⟩ := hGW k j
  obtain ⟨_,_,hY,hY'⟩ := hw.2.2.2.2 j k
  have hμ := Measure.restrict_mono_set volume hsub
  have hres := ENNReal.toReal_mono hY.eLpNorm_ne_top (eLpNorm_mono_measure _ hμ)
  exact hentry |s| hb (hsmall.trans (by norm_num)) k j u v t a N (G k j) (W k j)
    (fun x hx => hpoint x (closedBall_subset_ball hrρ hx)) hX (hY.mono_measure hμ)
    (hX'.trans (mul_le_mul_of_nonneg_right hbm hb.le))
    (hres.trans (hY'.trans (mul_le_mul_of_nonneg_right hkm hb.le)))
    hG hW (hG'.trans ham) (hW'.trans ham) hw'

end RemovableSingularityLean.OneSidedCurvature
