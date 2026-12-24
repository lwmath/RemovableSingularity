/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeCutSurface
public import RemovableSingularityLean.OneSidedCurvature.TubeCutEnergy
import RemovableSingularityLean.OneSidedCurvature.TubeCutParameters
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Positivity

/-!
# A cutoff of arbitrarily small relative energy

§4. Construct a compactly supported Lipschitz test
equal to one at all selected heights and tilts. Its energy on the
low region is small relative to the energy below four times the
scale. The constants are independent of the window and shift.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1

theorem tube_cut_small {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c η₀ : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧ η₀ ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U V₁ V₂ : Set E3} {e : E3} {w : E3 → ℝ} {τ η t ℓ : ℝ},
      let h := graphHeight e w
      let H := fun x => h x + τ
      let f := tubeTilt S e w
      let D := tubeDefect S (leafNormal h) (tubeReference e w)
      let A := {x ∈ S ∩ V₁ | H x < 2 * t ∧ δ ≤ f x}
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖fderiv ℝ w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖fderiv ℝ (fderiv ℝ w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → proper_in S U → stationary F S U →
      ℓ ∈ Ioc (0 : ℝ) 1 → t ∈ Ioc (0 : ℝ) (c * ℓ) → η ∈ Ioo (0 : ℝ) η₀ →
      IsCompact (closure V₁) → cthickening ℓ V₁ ⊆ V₂ → V₂ ⊆ U →
      cthickening ℓ V₁ ⊆ ball 0 (1 / 4) →
      ∃ ζ : E3 → ℝ, (∃ b, LipschitzOnWith b ζ S) ∧ HasCompactSupport (S.domRestrict ζ) ∧
        (∀ x ∈ A, ζ x = 1) ∧
        (∫⁻ y in {y ∈ S | H y < 2 * t}, E (ζ y ^ 2 + ‖gapBaseGradient S ζ y‖ ^ 2) ∂μ) ≤
          E ε * ∫⁻ y in S ∩ V₂, tubeRayEnergy H f D t η y ∂μ := by
  obtain ⟨C,B₀,hC,hB,harea⟩ := tube_ball_mass_uniform hl hL hJ₀ hδ
  obtain ⟨n,c,η₀,hn,hc,hη₀,hchoose⟩ := tube_cut_parameters (L := L) hC hB hε
  refine ⟨c,η₀,hc,hη₀,?_⟩
  intro F hb hh hf hell hjoint
    S U V₁ V₂ e w τ η t ℓ h H f D A ho hu he hw hd hm hs hp hstat hℓ ht hη hk hth hv hball
  obtain ⟨htℓ,ht₁,ht₂,hsmall,hall⟩ := hchoose hℓ ht hη
  have hsub := cthickening_mono htℓ V₁
  obtain ⟨Z,hz,ha,hcov,hmass⟩ := harea hb hh hf hell hjoint (τ := τ) ho hu he hw hd hm hs hp hstat
    ⟨ht.1,ht₁⟩ ht₂ ⟨hη.1,hη.2.trans_le hη₀.2⟩ hk (hsub.trans hth) hv (hsub.trans hball)
  let K := cthickening ℓ (closure V₁)
  have hkv : K ⊆ V₂ := by unfold K; rwa [cthickening_closure]
  have hkc : IsCompact (S ∩ K) := hp.isCompact_inter hk.cthickening (hkv.trans hv)
  have hvn : {y ∈ S | ∃ z ∈ Z, intrinsicEDist S z y < E (tubeCutScale n * t)} ⊆ S ∩ K := by
    rintro y ⟨hy,z,hz',hzy⟩
    refine ⟨hy,mem_cthickening_of_edist_le y z ℓ (closure V₁)
      (subset_closure (ha hz').1.2) ?_⟩
    rw [edist_comm]
    exact (edist_le_intrinsicEDist _ _ _).trans (hzy.le.trans
      (ENNReal.ofReal_le_ofReal (hall n le_rfl).1))
  obtain ⟨ζ,hlip,hcomp,heq,hzeta,hg⟩ := tube_cut_surface hs hn ht.1 hkc inter_subset_left hvn
  refine ⟨ζ,hlip,hcomp,fun x hx => heq x hx.1.1 (hcov x hx),?_⟩
  have hH : ContinuousOn H S := fun x hx =>
    (graphHeight_jet_bounds he (hw x (hp.1 hx)) (hd x (hp.1 hx))
      (hm x (hp.1 hx))).1.continuousAt.continuousWithinAt.add continuousWithinAt_const
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsmall) _)
  refine tube_cut_energy hs hz hH hC ht.1 hn ?_ hzeta hg
  intro j hj
  obtain ⟨hjt,hjη,hjs⟩ := hall j hj
  exact hmass _ (tube_cut_scale j).1 hjη hjs ((cthickening_mono hjt V₁).trans hth)


end RemovableSingularityLean.OneSidedCurvature
