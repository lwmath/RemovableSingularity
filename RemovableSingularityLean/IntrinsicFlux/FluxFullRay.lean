/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
public import RemovableSingularityLean.IntrinsicFlux.FluxMoments
public import RemovableSingularityLean.IntrinsicFlux.FluxStop
import RemovableSingularityLean.IntrinsicFlux.FluxCoreScale
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith

/-!
# The core trace and two moments on the full minimizing interval

§5. Fix the ceiling before the surface.
Take the same centers and fan for the trace, the stopping time and
both defect estimates. A terminal tie is allowed. No stability or
multiplicity bound enters.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff
local notation "Q" => ℝ × ℝ

open scoped NNReal
local notation "B" => Metric.ball (0 : E3) 1

theorem flux_full_ray {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ {S U V P W : Set E3} {p a b : E3} {d k δ : ℝ} {A : Q → E3 × E3},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      P ⊆ S → p ∈ P → ‖p‖ < 1 / 4 → IsCompact W → W ⊆ U →
      (∀ x ∈ S, D S p x ≤ E d → x ∈ W) →
      d ∈ Ioc (0 : ℝ) (1/8) → k ∈ Ioc (0 : ℝ) (1/128) → H * (2*d)^2 ≤ 1 / 8 →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) →
      (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (4 * (k * R S d p)) →
        d / 2 ≤ R S d p * (1 + gapBaseCurvature S x) ∧
        R S d p * (1 + gapBaseCurvature S x) ≤ 2) →
      (∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧ fluxRadius S P d k x ≤ 5/4 * R S d x) →
      Metric.closedBall p (2*d) ⊆ V → 0 < δ →
      MassFlowOn S A (Ioo (-δ) (2*d)) →
      (∀ θ, A (0,θ) = (p,rayDirection a b θ)) →
      ‖a‖ = 1 → ‖b‖ = 1 → ⟪a,b⟫ = 0 →
      ∃ j₀ m₀ : Q → ℝ, ∀ θ : ℝ,
        let γ := fun t => (A (t,θ)).1
        let K := fun t => massGauss S (γ t)
        let j := fun t => j₀ (t,θ)
        let m := fun t => m₀ (t,θ)
        j 0 = 0 ∧ m 0 = 1 ∧ ContinuousOn K (Ico 0 (2*d)) ∧
        (∀ t ∈ Ico 0 (2*d), K t ≤ H) ∧
        (∀ t ∈ Ico 0 (2*d),
          let L := fderiv ℝ (fun y => (A y).1) (t,θ)
          ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
          ⟪L (0,1), L (0,1)⟫ = j t ^ 2 ∧
          HasDerivAt j (m t) t ∧ HasDerivAt m (-K t * j t) t ∧
          t/2 ≤ j t ∧ 0 < m t) ∧
        let l := k * R S d p / 20
        ∃ T ∈ Ico (2*l) (2*d),
            (∀ t ∈ Ico 0 (2*d), fluxRadius S P d k (γ t) = l + t ↔ t ≤ T) ∧
            (∀ t ∈ Icc 0 T, D S p (γ t) = E t ∧
              fluxEnvelope S P d k (γ t) = fluxCost S d k p (γ t) ∧ l+t ≤ 5/4 * R S d (γ t)) ∧
            ∀ {f : ℝ → ℝ} {L : ℝ≥0}, LipschitzOnWith L f (Icc l T) →
              let u := fluxDefect j m l
              let q := fun t => gapBaseCurvature S (γ t)
              f l ^ 2 * (j l / l) +
                (∫ t in l..T, j t * (f t ^ 2 * (|u t| / (l+t) + u t ^ 2))) ≤
                (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)) *
                  ∫ t in l..T, j t * ((deriv f t)^2 + (1 + q t ^ 2) * f t ^ 2) := by
  obtain ⟨H,hH,hray⟩ := flux_ray hl hb hh hf hell
  refine ⟨H,hH,?_⟩
  intro S U V P W p a b d k δ A hs hprop ho hstat hPS hp hpos hW hWU hwin hd hk hsmall
    hsep hfour hbnd hv hδ hA h0 ha hb hab
  obtain ⟨j₀,m₀,he⟩ := hray hs hprop ho hstat hpos hδ hd.1 hd.2 hsmall hA h0 ha hb hab
  refine ⟨j₀,m₀,?_⟩
  intro θ γ K j m
  obtain ⟨hj,hm,hK,hceil,hjac,hi⟩ := he θ
  have he₀ := fun θ => congrArg Prod.fst (h0 θ)
  obtain ⟨hmap,hc,T,hT,hiff,hrt⟩ := flux_stop hs hPS hp (hprop.isCompact_inter hW hWU)
    inter_subset_left (fun x hx h => ⟨hx,hwin x hx h⟩) hd hk hsep hbnd hv hδ hA he₀ θ
  refine ⟨hj,hm,hK,hceil,hjac,T,hT,hiff,hrt,?_⟩
  intro f L hf
  let l := k * R S d p / 20
  have hl : 0 < l := div_pos (mul_pos hk.1 (cappedRadius_pos hs hd.1 (hPS hp))) (by norm_num)
  have hlt : l ≤ T := by linarith only [hl,show 2*l ≤ T from hT.1]
  have hsub : Icc l T ⊆ Ico 0 (2*d) := fun _ h => ⟨hl.le.trans h.1,h.2.trans_lt hT.2⟩
  have hq := (RemovalCriteria.continuousOn_gapBaseCurvature hs).comp hc
    (hmap.mono_right inter_subset_left)
  have hcore := flux_core_scale hs hd.1 hk.1 hk.2 hfour hp hδ hA he₀
  refine flux_moments (q := fun t => gapBaseCurvature S (γ t)) (K := K) hl hT.1 hH
    (fun t h => (hjac t (hsub h)).2.2.2.1) (fun t h => (hjac t (hsub h)).2.2.2.2.2.2)
    (fun t h => (div_nonneg (hsub h).1 zero_le_two).trans (hjac t (hsub h)).2.2.2.2.2.1)
    hf (hq.mono hsub) (by positivity) ?_ (hK.mono hsub)
    (fun t h => mass_gauss_abs_le hs (hmap (hsub h)).1) ?_
  · exact fun t h => (hcore t ⟨hl.le.trans h.1,h.2⟩ θ).2 (f t)
  exact hi hl hlt hT.2 (fun t h => (hrt t ⟨hl.le.trans h.1,h.2⟩).2.2) hf

end RemovableSingularityLean.IntrinsicFlux
