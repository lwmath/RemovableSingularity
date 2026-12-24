/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.RadialGamma
public import RemovableSingularityLean.Weights.BandCore
import RemovableSingularityLean.Foundations.Extension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Support and regularity of the last test

§7. The band margins give a compact support in the
punctured ball. The retraction supplies ambient representatives of
the two smooth factors. No regularity of W off its band is used.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory Asymptotics
open LocalGeometry OneSidedCurvature RemovalCriteria IntrinsicFlux Weights
open scoped Real ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => radialMeasure
local notation "Cov" => E3 →L[ℝ] ℝ
open Real


private theorem radial_compact_test {K S : Set E3} {f : E3 → ℝ}
    (hp : proper_in S P₀) (hk : IsCompact K) (hks : K ⊆ S)
    (hf : LocallyLipschitzOn S f) (hsub : ∀ x ∈ S, f x ≠ 0 → x ∈ K) :
    (∃ J, LipschitzOnWith J f S) ∧ HasCompactSupport (S.domRestrict f) := by
  have hK : IsCompact ((Subtype.val : S → E3) ⁻¹' K) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact hk
    · exact fun x hx => ⟨⟨x,hks hx⟩,rfl⟩
  refine ⟨?_,HasCompactSupport.of_support_subset_isCompact hK fun x hx => hsub x x.property hx⟩
  obtain ⟨r,hr,hru⟩ := hk.exists_cthickening_subset_open
    (isOpen_ball.sdiff isClosed_singleton) (hks.trans hp.1)
  have hc := hp.isCompact_inter hk.cthickening hru
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (hf.mono inter_subset_left)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (hf.continuousOn.mono hks)
  let b := max L (M / r).toNNReal
  have hb : M / r ≤ (b : ℝ) :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hxy (x) (hx : x ∈ S) (hx' : f x ≠ 0) (y) (hy : y ∈ S) :
      dist (f x) (f y) ≤ (b : ℝ) * dist x y := by
    have hu := hsub x hx hx'
    by_cases hz : y ∈ cthickening r K
    · exact (hL.weaken (le_max_left L (M/r).toNNReal)).dist_le_mul x
        ⟨hx,self_subset_cthickening _ hu⟩ y ⟨hy,hz⟩
    have hz' : f y = 0 := by
      by_contra h
      exact hz (self_subset_cthickening _ (hsub y hy h))
    have hd : r ≤ dist x y := by
      rw [dist_comm]
      exact le_of_not_ge fun h => hz (mem_cthickening_of_dist_le y x r _ hu h)
    rw [hz',dist_zero_right]
    exact (hM x hu).trans (((div_le_iff₀ hr).mp hb).trans
      (mul_le_mul_of_nonneg_left hd b.coe_nonneg))
  refine ⟨b,LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hx' : f x = 0
  · by_cases hy' : f y = 0
    · rw [hx',hy',dist_self]
      exact mul_nonneg b.coe_nonneg dist_nonneg
    rw [dist_comm,dist_comm x y]
    exact hxy y hy hy' x hx
  exact hxy x hx hx' y hy

private theorem radial_last_local {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {D : Set E3} {W χ : E3 → ℝ}
    (hw : ∀ x ∈ D, 0 < W x) (hreg : bandRegular E3 S D W)
    (hχ : LocallyLipschitzOn S χ)
    (hz : ∀ x ∈ S, x ∉ D → χ =ᶠ[𝓝[S] x] fun _ => 0) (θ b : ℝ) :
    LocallyLipschitzOn S (radialLastTest F N e W χ θ b) := by
  intro x hx
  by_cases h : x ∈ D
  · obtain ⟨p,hpx,hc',hm,he',_⟩ := band_retract hs hx
      (norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2))
    have hW := hreg p x hc' hm (by rwa [hpx])
    have hpos : 0 < W (p x) := by rw [hpx]; exact hw x h
    have hg := radial_G_c1 hL hf hell hs hp.1 hc hn he hγ
    have hG : ContDiffAt ℝ 1 (fun z => radialG F N e (p z)) x :=
      ((hg _ hm.self_of_nhds).comp x hc'.contDiffWithinAt (mapsTo_preimage p S)).contDiffAt hm
    let T := fun q : E3 × ℝ => b * q.2 *
      (√(W (p q.1)) * exp (θ * radialG F N e (p q.1) / 2))
    let P := fun y => (y,χ y)
    have hT : ContDiffAt ℝ 1 T (P x) := by
      have ha : ContDiffAt ℝ 1 (fun z => √(W (p z))) x :=
        (Real.contDiffAt_sqrt hpos.ne').comp x hW
      have hb : ContDiffAt ℝ 1 (fun z => exp (θ * radialG F N e (p z) / 2)) x :=
        ((contDiffAt_const.mul hG).div_const _).exp
      exact (contDiffAt_const.mul contDiffAt_snd).mul
        ((ha.mul hb).comp (P x) contDiffAt_fst)
    obtain ⟨A,u,hu,hA⟩ := hT.exists_lipschitzOnWith
    obtain ⟨B,v,hv,hB⟩ := hχ hx
    have hP : ContinuousWithinAt P S x := continuousWithinAt_id.prodMk (hχ.continuousOn x hx)
    have hL' : LipschitzOnWith (max 1 B) P v := LipschitzWith.id.lipschitzOnWith.prodMk hB
    let k := (v ∩ P ⁻¹' u) ∩ {y | p y = y}
    have hd : LipschitzOnWith (A * max 1 B) (T ∘ P) k :=
      hA.comp (hL'.mono fun _ hy => hy.1.1) (fun _ hy => hy.1.2)
    refine ⟨A * max 1 B,k,inter_mem (inter_mem hv (hP hu)) he',?_⟩
    intro y hy z hz'
    simpa only [Function.comp_apply,T,P,radialLastTest,show p y = y from hy.2,
      show p z = z from hz'.2] using hd hy hz'
  refine ⟨0,{y | χ y = 0},hz x hx h,?_⟩
  intro y hy z hz'
  simp [radialLastTest,show χ y = 0 from hy,show χ z = 0 from hz']

theorem radial_band_test {S : Set E3} {M : ℝ} {j : ℕ} {δ : ℕ → ℝ} {f : E3 → ℝ}
    (hp : proper_in S P₀) (hM : 0 < M) (hl : LocallyLipschitzOn S f)
    (hz : ∀ x ∈ S, x ∉ countCore S M δ j → f x = 0) :
    (∃ J, LipschitzOnWith J f S) ∧ HasCompactSupport (S.domRestrict f) ∧
      ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ exp (-M/2) := by
  let K := S ∩ (closedBall 0 (exp (-M/2)) \ ball 0 (exp (-3*M/2)))
  have hk : IsCompact K := hp.isCompact_inter_annulus (exp_pos _) (exp_lt_one_iff.mpr
    (by linarith only [hM]))
  have hsub (x) (hx : x ∈ S) (hfx : f x ≠ 0) : x ∈ K := by
    have hu : x ∈ countCore S M δ j := by
      by_contra h
      exact hfx (hz x hx h)
    obtain ⟨hx₀,h₁,h₂⟩ := count_band_subset M j hu.1.2
    unfold logRadius at h₁ h₂
    refine ⟨hx,mem_closedBall_zero_iff.mpr ?_,?_⟩
    · rw [← log_le_log_iff hx₀ (exp_pos _),log_exp]
      linarith only [h₁]
    rw [mem_ball_zero_iff,not_lt,← log_le_log_iff (exp_pos _) hx₀,log_exp]
    linarith only [h₂]
  obtain ⟨hl',hk'⟩ := radial_compact_test hp hk inter_subset_left hl hsub
  exact ⟨hl',hk',fun x hx hz => mem_closedBall_zero_iff.mp (hsub x hx hz).2.1⟩

theorem radial_last_admissible {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      (L ≤ F y n ∧ F y n ≤ L⁻¹) ∧ mixed_derivatives_bounded (N := E3) F y n L⁻¹ ∧
      ∀ w : E3, ⟪n, w⟫ = 0 →
        L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w)
    {S : Set E3} {N e : E3 → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hc : ContinuousOn N S)
    (hn : ∀ x ∈ S, euclideanUnitNormal S x (N x))
    (he : ∀ x ∈ S, ‖e x‖ = 1 ∧ ⟪N x,e x⟫ = 0)
    (hγ : ∀ x ∈ S, radialSpeed N x • (‖x‖ • tubeCross (N x) (e x)) = tubeCross (N x) x)
    {M : ℝ} {j : ℕ} {δ : ℕ → ℝ} {W χ : E3 → ℝ} (hM : 0 < M)
    (hw : ∀ x ∈ countDomain S M δ j, 0 < W x)
    (hreg : bandRegular E3 S (countDomain S M δ j) W) (hχ : LocallyLipschitzOn S χ)
    (hz : ∀ x ∈ S, x ∉ countCore S M δ j → χ =ᶠ[𝓝[S] x] fun _ => 0) (θ b : ℝ) :
    let f := radialLastTest F N e W χ θ b
    (∃ J, LipschitzOnWith J f S) ∧ HasCompactSupport (S.domRestrict f) ∧
      ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ exp (-M/2) := by
  intro f
  have hz' (x) (hx : x ∈ S) (hx' : x ∉ countDomain S M δ j) :=
    hz x hx (fun h => hx' (count_core_subset S M δ j h))
  have hl := radial_last_local hL hf hell hs hp hc hn he hγ hw hreg hχ hz' θ b
  apply radial_band_test (δ := δ) (j := j) hp hM hl
  intro x hx h
  simp [radialLastTest,(hz x hx h).self_of_nhdsWithin hx]

end RemovableSingularityLean.StableRemoval
