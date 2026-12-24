/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
public import RemovableSingularityLean.IntrinsicFlux.FluxTerminalDirection
import RemovableSingularityLean.IntrinsicFlux.FluxTerminalIntegral
public import RemovableSingularityLean.IntrinsicFlux.FluxSlice
import RemovableSingularityLean.IntrinsicFlux.FluxMargin
import RemovableSingularityLean.IntrinsicFlux.FluxStrip
import RemovableSingularityLean.IntrinsicFlux.FluxRegular
import RemovableSingularityLean.IntrinsicFlux.FluxRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Angular terminal estimate on a contributing fan

§5. Choose a scale before the stationary patch. On any
contributing fan the terminal angular trace is bounded with constant
16/u for the curvature supremum at scale u. This is the angular
bound, prior to identification with the two traces along the interface.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real NNReal
local notation "Q" => ℝ × ℝ

open MeasureTheory Metric
local notation "B" => Metric.ball (0 : E3) 1

/-- Angular integral at the last minimizing time in each direction. -/
@[expose] noncomputable def fluxAngularTrace (S : Set E3) (s f : E3 → ℝ)
    (X : Q → E3) (T : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioc (-π) π, fluxTerminalWeight S s f X (T θ,θ)

theorem flux_terminal_cell {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {S U V P : Set E3} {p a b : E3} {d k δ : ℝ} {A : Q → E3 × E3} {T : ℝ → ℝ},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      P ⊆ S → p ∈ P → ‖p‖ < 1 / 4 → 0 < d → d ≤ r → 0 < k →
      (∀ y ∈ S ∩ V, fluxEnvelope S P d k y < ⊤ ∧ fluxRadius S P d k y ≤ 5/4 * R S d y) →
      (∃ x ∈ S, closedBall x (13/4*d) ⊆ V ∧ fluxEnvelope S P d k x = fluxCost S d k p x) →
      0 < δ → ‖a‖ = 1 → ‖b‖ = 1 → ⟪a,b⟫ = 0 →
      MassFlowOn S A (Ioo (-δ) (2*d)) → (∀ θ, A (0,θ) = (p,rayDirection a b θ)) →
      InjOn (rayDirection a b) (Ioc (-π) π) →
      let s := fluxRadius S P d k
      let l := k * R S d p / 20
      let X := fun q => (A q).1
      (∀ θ ∈ Ioc (-π) π, T θ ∈ Ico (2*l) (2*d) ∧
        ∀ t ∈ Ico 0 (2*d), s (X (t,θ)) = l + t ↔ t ≤ T θ) →
      ∀ {u : ℝ}, u ∈ Ioc 0 (1/4) → ∀ {f : E3 → ℝ}, LocallyLipschitzOn S f →
        E svAreaFactor * fluxAngularTrace S s f X T ≤
          E (4/(u/4)) * ∫⁻ y in X '' fluxParams S P d k p A, fluxStarEnergy S s f u y
            ∂surfaceMeasure E3 := by
  obtain ⟨H,hH,hray⟩ := flux_ray hl hb hh hf hell
  obtain ⟨r,hr,hr',hreg⟩ := flux_regular_fans hl hb hh hf hell
  have hc : ContinuousAt (fun d : ℝ => H * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, H * (2*d)^2 < 1 / 8 :=
    hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min r (ε/2),by positivity,?_⟩
  rintro S U V P p a b d k δ A T hs hp ho hstat hPS hp' hpos hd hd' hk hbnd
    ⟨x,hx,hmargin,hmin⟩ hδ ha hb hab hA h0 hinj s l X hstop u hu f htest
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  have hsmall : H * (2*d)^2 < 1 / 8 := he' (show d ∈ ball (0 : ℝ) ε by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    linarith only [hε,hd₂])
  have hv := flux_margin hd hx hmargin hbnd hmin
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp'))) (by norm_num)
  have hmap (θ) : MapsTo (fun t => X (t,θ)) (Ico 0 (2*d)) (S ∩ V) :=
    (flux_strip (S := S) (A := A) (V := V) (p := p) (P := P) (k := k) hd hδ hA
      (fun φ => congrArg Prod.fst (h0 φ)) hv
      (fun y hy z hz => flux_radius_lipschitz (hbnd y hy).1 (hbnd z hz).1) θ).1
  obtain ⟨j,m,hj⟩ := hray hs hp ho hstat hpos hδ hd (hd₁.trans hr') hsmall.le hA h0 ha hb hab
  refine flux_terminal_integral (j := j) (w := fun θ => fluxTerminalWeight S s f X (T θ,θ))
    hs hp ho hPS hp' hk hd hu hδ hA h0 hinj htest ?_ ?_ ?_ ?_
  · intro q hq
    exact (hbnd _ (hmap q.2 ⟨hl.le.trans hq.1.1.1.le,hq.1.1.2⟩)).2
  · intro q hq
    obtain ⟨G,he,hG,_,_,hw⟩ := hreg hs hp ho hstat hpos hδ hd hd₁ hA h0 ha hb hab q
      ⟨hl.trans hq.1.1.1,hq.1.1.2⟩
    exact ⟨G,he,hG,hw.mono fun _ h => h.2.1⟩
  · intro q hq
    obtain ⟨h₁,h₂,h₃,_,_,h₄,_⟩ := (hj q.2).2.2.2.2.1 q.1
      ⟨hl.le.trans hq.1.1.1.le,hq.1.1.2⟩
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro θ hθ hdif
  obtain ⟨ht,hiff⟩ := hstop θ hθ
  have hslice := (flux_params_slice (A := A) (P := P) (p := p) (k := k) hθ ht.2 hl hiff).1
  rw [hslice]
  obtain ⟨hj₀,hm₀,_,hK,hjac,_⟩ := hj θ
  refine flux_terminal_direction (θ := θ) (s := s) (j := fun t => j (t,θ))
    (m := fun t => m (t,θ)) hs hδ hA hl ht hu hH hsmall.le hj₀ hm₀ htest hK ?_ ?_ ?_
  · intro t h
    obtain ⟨_,_,h₁,h₂,h₃,_⟩ := hjac t h
    exact ⟨h₁,h₂,h₃⟩
  · intro t h
    have hi : t ∈ Ico 0 (2*d) := ⟨hl.le.trans h.1,h.2.trans_lt ht.2⟩
    have he := (hiff t hi).mpr h.2
    exact ⟨he,he.symm.trans_le (hbnd _ (hmap θ hi)).2⟩
  rw [ae_restrict_iff' measurableSet_Ioc,← hslice]
  exact hdif

end RemovableSingularityLean.IntrinsicFlux
