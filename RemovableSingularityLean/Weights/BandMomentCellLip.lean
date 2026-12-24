/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellTaper
public import RemovableSingularityLean.IntrinsicFlux.FluxRegularJacobi
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Lipschitz test supported inside the open cells

§7. An inverse chart may cross the angular seam.
Continue the stopping time through the seam before taking the
local Lipschitz bound.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric MeasureTheory Real Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

local notation "Q" => ℝ × ℝ
local notation "I" => Icc (-π) π
local notation "Θ" => Ioc (-π) π
local notation "R" => cappedRadius

variable {S W V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3} {T : E3 → ℝ → ℝ}

private theorem band_moment_taper_smooth (l : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (fun z : Q × ℝ => bandMomentTaper l n z.2 z.1.1 * z.1.2) := by
  have hc : ContDiff ℝ 1 fluxRadiusCut := flux_radius_cut.1.of_le (by simp)
  have hu : ContDiff ℝ 1 (fun z : Q × ℝ => z.1.1) := contDiff_fst.fst
  have h₁ : ContDiff ℝ 1 (fun z : Q × ℝ => fluxRadiusCut (2*z.1.1/l)) :=
    hc.comp (((contDiff_const (c := (2:ℝ))).mul hu).div_const l)
  have h₂ : ContDiff ℝ 1 (fun z : Q × ℝ => fluxRadiusCut ((((n:ℝ)+1)/l)*(z.2 - z.1.1))) :=
    hc.comp ((contDiff_const (c := ((n:ℝ)+1)/l)).mul (contDiff_snd.sub hu))
  exact (h₁.mul h₂).mul contDiff_fst.snd

private theorem band_moment_taper_lip {x : E3} {G : E3 → Q} {Z : E3 → ℝ}
    {L : ℝ≥0} {τ : ℝ → ℝ} (hτ : LipschitzWith L τ) (hg : ContDiffAt ℝ 1 G x)
    (hz : ContDiffAt ℝ 1 Z x) {F : Q × ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ (M : ℝ≥0) (B : Set E3), B ∈ 𝓝 x ∧ LipschitzOnWith M
      (fun y => F (((G y).1,Z y),τ (G y).2)) B := by
  let a := fun y => ((G y).1,Z y)
  let b := fun y => (a y,τ (G y).2)
  obtain ⟨M,U,hU,hm⟩ := (hg.fst.prodMk hz).exists_lipschitzOnWith
  obtain ⟨N,V,hV,hn⟩ := hg.snd.exists_lipschitzOnWith
  have hb : LipschitzOnWith (max M (L*N)) b (U ∩ V) :=
    (hm.mono inter_subset_left).prodMk (hτ.comp_lipschitzOnWith (hn.mono inter_subset_right))
  obtain ⟨K,W,hW,hK⟩ := hF.contDiffAt (x := b x) |>.exists_lipschitzOnWith
  have ht : ContinuousAt b x :=
    (hg.fst.continuousAt.prodMk_nhds hz.continuousAt).prodMk_nhds
      (hτ.continuous.continuousAt.comp hg.snd.continuousAt)
  exact ⟨_,(U ∩ V) ∩ b ⁻¹' W,inter_mem (inter_mem hU hV) (ht hW),
    hK.comp (hb.mono inter_subset_left) (fun _ h => h.2)⟩

theorem band_moment_cell_lip (hs : embedded_surface S) (hp : proper_in S W) (ho : IsOpen W)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    (hd' : d ≤ 1/8) (hK : K ⊆ ball (0:E3) (1/4)) {G : ℝ}
    (hG : 0 ≤ G) (hsmall : G * (2*d)^2 ≤ 1/8)
    (hGauss : ∀ x ∈ S, x ∈ closedBall (0:E3) (1/2) → massGauss S x ≤ G)
    {u Z : E3 → ℝ} {n : ℕ}
    (hu : ∀ x ∈ tsupport u, bandMomentCell S P V d k T A x)
    (he : ∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ),
      u (A p (t,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) t)
    (hz : ∀ x, bandMomentCell S P V d k T A x →
      ∃ g : E3 → ℝ, ContDiffAt ℝ 1 g x ∧ Z =ᶠ[𝓝[S] x] g) :
    LocallyLipschitzOn S (fun x => u x * Z x) := by
  intro x hx
  by_cases h : x ∈ tsupport u
  · obtain ⟨z,hz',hf⟩ := hz x (hu x h)
    obtain ⟨p,hp',θ,hθ,t,ht,rfl⟩ := hu x h
    obtain ⟨L,τ,hτ,heτ,hseam⟩ := band_moment_cell_times hs hp ho hd hk hsel hp'
    have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨⟨a,b,δ,hδ,ha,hb,hab,hA,h0,_⟩,_,_,_,hstop⟩ := hfan p hp'
    have hpos : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hsel.2.1 hp'.1).2)
    obtain ⟨_,_,_,hinv⟩ := flux_regular_jacobi hs hp ho hpos hδ hd hd' hG hsmall
      hA h0 ha hb hab hGauss
    have hq : t ∈ Ioo 0 (2*d) := ⟨ht.1,ht.2.trans (hstop θ hθ).1.2⟩
    obtain ⟨_,g,hgx,hg,_,hback⟩ := hinv (t,θ) hq
    let x := (A p (t,θ)).1
    let l := k * R S d p / 20
    have ht' : (g x).1 < τ (g x).2 := by rw [show g x = (t,θ) from hgx]; exact ht.2.trans_eq (heτ hθ).symm
    have hθ' : (g x).2 ∈ Ioo (-π) (3*π) := by
      rw [show g x = (t,θ) from hgx]
      exact ⟨hθ.1,hθ.2.trans_lt (by linarith only [Real.pi_pos])⟩
    have hs₁ : ∀ᶠ y in 𝓝[S] x, (g y).2 ∈ Ioo (-π) (3*π) :=
      (hg.snd.continuousAt.eventually (isOpen_Ioo.eventually_mem hθ')).filter_mono nhdsWithin_le_nhds
    have hs₂ : ∀ᶠ y in 𝓝[S] x, (g y).1 < τ (g y).2 :=
      Filter.Tendsto.eventually_lt hg.fst.continuousAt.continuousWithinAt
        (hτ.continuous.continuousAt.comp hg.snd.continuousAt).continuousWithinAt ht'
    obtain ⟨M,B,hB,hM⟩ := band_moment_taper_lip hτ hg hz' (band_moment_taper_smooth l n)
    let r := fun y => bandMomentTaper l n (τ (g y).2) (g y).1 * z y
    have hr : (fun y => u y * Z y) =ᶠ[𝓝[S] x] r := by
      filter_upwards [hback,hs₁,hs₂,hf] with y hy hy₁ hy₂ hzy
      obtain ⟨φ,hφ,hτφ,heq⟩ := hseam _ hy₁
      have hxy : (A p ((g y).1,φ)).1 = y :=
        (congrArg Prod.fst (heq _ hy.1)).symm.trans hy.2
      have huv := he p hp' φ hφ _ ⟨hy.1.1,hy₂.trans_eq hτφ⟩
      rw [hxy,← hτφ] at huv
      exact congrArg₂ (· * ·) huv hzy
    refine ⟨M,B ∩ {y | u y * Z y = r y},inter_mem (mem_nhdsWithin_of_mem_nhds hB) hr,?_⟩
    intro y hy w hw
    change edist (u y * Z y) (u w * Z w) ≤ _
    rw [show u y * Z y = r y from hy.2,show u w * Z w = r w from hw.2]
    exact hM hy.1 hw.1
  refine ⟨0,{y | u y = 0},mem_nhdsWithin_of_mem_nhds (notMem_tsupport_iff_eventuallyEq.mp h),?_⟩
  intro y hy w hw
  change edist (u y * Z y) (u w * Z w) ≤ _
  rw [show u y = 0 from hy,show u w = 0 from hw,zero_mul,zero_mul,edist_self]
  exact bot_le

end RemovableSingularityLean.Weights
