/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBranch
public import RemovableSingularityLean.IntrinsicFlux.FluxCeiling
import Mathlib.Tactic.Linarith

/-!
# A common radius for all local polar inverses

§5. Fix a positive scale before choosing any
stationary patch, center, direction or time. The Jacobi comparison
and velocity identity then give regular inverse branches throughout
the open positive-time cylinder.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

local notation "B" => Metric.ball (0 : E3) 1

theorem flux_regular_fans {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧
      ∀ {S U : Set E3} {p a b : E3} {d δ : ℝ} {A : Q → E3 × E3},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      ‖p‖ < 1 / 4 → 0 < δ → 0 < d → d ≤ r →
      MassFlowOn S A (Ioo (-δ) (2*d)) →
      (∀ θ, A (0,θ) = (p,rayDirection a b θ)) →
      ‖a‖ = 1 → ‖b‖ = 1 → ⟪a,b⟫ = 0 →
      ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
        ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
          (∀ᶠ w in 𝓝 q, G (A w).1 = w) ∧ ContDiffAt ℝ 2 (fun x => (G x).1) (A q).1 ∧
          ∀ᶠ x in 𝓝[S] (A q).1, (G x).1 ∈ Ioo 0 (2*d) ∧ (A (G x)).1 = x ∧
            gapBaseGradient S (fun y => (G y).1) x = (A (G x)).2 := by
  obtain ⟨H,hH,hceil⟩ := flux_ceiling hl hb hh hf hell
  have hc : ContinuousAt (fun d : ℝ => H * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, H * (2*d)^2 < 1 / 8 :=
    hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min (ε/2) (1/8),by positivity,min_le_right _ _,?_⟩
  intro S U p a b d δ A hs hp ho hstat hpos hδ hd hr hA h0 ha hb hab q hq
  have hK := hceil hs hstat hpos hδ (hr.trans (min_le_right _ _)) hA
    (fun θ => congrArg Prod.fst (h0 θ))
  have hd' := hr.trans (min_le_left _ _)
  have hc' : H * (2*d)^2 < 1 / 8 :=
    hsmall (show d ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos hd]
      linarith only [hε,hd'])
  exact flux_branch hs hp ho hδ hA
    (flux_immersion hs hp ho hd hδ hA h0 ha hb hab hH hK hc'.le) hq

end RemovableSingularityLean.IntrinsicFlux
