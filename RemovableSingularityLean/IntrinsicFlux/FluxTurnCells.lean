/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxTurnFan
import Mathlib.Tactic.Linarith

/-!
# One scale and one family of cells for the turning estimate

§5. Fix the scale before the stationary
patch, use a single finite center selection, and supply the actual fan
for each center attaining a support minimum. The angular density is
shared by every test on that fan.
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

open Metric
local notation "B" => Metric.ball (0 : E3) 1

theorem flux_turn_cells {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ H r k₀ : ℝ, 0 ≤ H ∧ 0 < r ∧ r ≤ 1 / 8 ∧ 0 < k₀ ∧ k₀ ≤ 1 / 128 ∧
      ∀ {k : ℝ}, 0 < k → k ≤ k₀ → ∀ {S U V K L : Set E3} {d : ℝ},
      embedded_surface S → FluxPatchStationary F S → proper_in S U → IsOpen U → IsOpen V →
      IsCompact K → K ⊆ U ∩ ball (0 : E3) (1 / 4) → IsCompact L → L ⊆ U →
      0 < d → d ≤ r →
      (∀ x ∈ S ∩ V, closedBall x d ⊆ K) → (∀ p ∈ S ∩ K, closedBall p (2*d) ⊆ L) →
      ∃ P : Set E3, P.Finite ∧ P ⊆ S ∩ K ∧
        P.PairwiseDisjoint (fun p => {x ∈ S | D S p x < E (k * R S d p)}) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) ∧
        (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (4 * (k * R S d p)) →
          d / 2 ≤ R S d p * (1 + gapBaseCurvature S x) ∧
          R S d p * (1 + gapBaseCurvature S x) ≤ 2) ∧
        (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (2 * (k * R S d p / 20)) →
          (fluxRadius S P d k x)⁻¹ ≤ 40 / (k * d) * (1 + gapBaseCurvature S x)) ∧
        (∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧
          k * R S d x / 20 ≤ fluxRadius S P d k x ∧
          fluxRadius S P d k x ≤ 5 / 4 * R S d x ∧
          fluxRadius S P d k x ≤ (1 + 2*k + k/20) * d ∧ fluxRadius S P d k x < 2*d) ∧
        (∀ x ∈ S ∩ V, ∀ y ∈ S ∩ V,
          edist (fluxRadius S P d k x) (fluxRadius S P d k y) ≤ D S x y) ∧
        (∀ x ∈ S ∩ V, x ∉ P →
          ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
            (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
            (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
            ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
              ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧
                fluxRadius S P d k y ≤ u y) ∧
        ∀ p ∈ P, (∃ x ∈ S, closedBall x (13/4*d) ⊆ V ∧
          fluxEnvelope S P d k x = fluxCost S d k p x) →
        ∃ (a b : E3) (δ : ℝ) (A : Q → E3 × E3), 0 < δ ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a,b⟫ = 0 ∧
          MassFlowOn S A (Ioo (-δ) (2*d)) ∧ (∀ θ, A (0,θ) = (p,rayDirection a b θ)) ∧
          InjOn (rayDirection a b) (Ioc (-π) π) ∧
          (∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y → fluxEnvelope S P d k y < ⊤ →
            fluxRadius S P d k y < 2*d →
            ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A (T,φ)).1 = y ∧ D S p y = E T) ∧
          let s := fluxRadius S P d k
          let l := k * R S d p / 20
          ∃ j₀ : Q → ℝ,
            ∀ θ ∈ Ioc (-π) π, let γ := fun t => (A (t,θ)).1
              let j := fun t => j₀ (t,θ)
              (∀ t ∈ Ico 0 (2*d), let L := fderiv ℝ (fun y => (A y).1) (t,θ)
                ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
                ⟪L (0,1), L (0,1)⟫ = j t ^ 2 ∧ t/2 ≤ j t) ∧
              ∃ T ∈ Ico (2*l) (2*d),
                (∀ t ∈ Ico 0 (2*d), s (γ t) = l + t ↔ t ≤ T) ∧
                γ T ∈ fluxInterface S s ∧
                (∀ t ∈ Ioo 0 T, γ t ∉ fluxInterface S s ∧ fluxIncoming S s (γ t) = {(A (t,θ)).2}) ∧
                (∀ t ∈ Ioo 0 T, fluxError S s (γ t) = fluxPolarError A l (t,θ)) ∧
                ∀ {f : ℝ → ℝ} {L : ℝ≥0}, LipschitzOnWith L f (Icc l T) →
                  let u := fluxError S s
                  let q := fun t => gapBaseCurvature S (γ t)
                  f l ^ 2 * (j l / l) +
                    (∫ t in l..T, j t * (f t ^ 2 * (|u (γ t)| / s (γ t) + u (γ t) ^ 2))) ≤
                    (65 * (1 + 4 * (40 / (k * d)) ^ 2) + (256 + 136 * H)) *
                      ∫ t in l..T, j t * ((deriv f t)^2 + (1 + q t ^ 2) * f t ^ 2) := by
  obtain ⟨H,r,hH,hr,hr',hturn⟩ := flux_turn_fan hl hb hh hf hell
  obtain ⟨r₁,k₀,hr₁,_,hk₀,hk₀',hcell⟩ := flux_cells hl hb hh hf hell
  have hc : ContinuousAt (fun d : ℝ => H * (2*d)^2) 0 :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, H * (2*d)^2 < 1 / 8 :=
    hc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨H,min r (min r₁ (ε/2)),k₀,hH,by positivity,(min_le_left _ _).trans hr',hk₀,hk₀',?_⟩
  intro k hk hk' S U V K L d hs hstat hp ho hv hK hKU hL hLU hd hd' hm hn
  obtain ⟨hd₁,hd₂,hd₃⟩ := (show d ≤ r ∧ d ≤ r₁ ∧ d ≤ ε/2 by
    simpa only [le_min_iff] using hd')
  have hsmall : H * (2*d)^2 < 1 / 8 := he' (show d ∈ ball (0 : ℝ) ε by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
    linarith only [hε,hd₃])
  obtain ⟨P,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip,hmin⟩ :=
    hcell hk hk' hs hstat hp ho hv hK hKU hL hLU hd hd₂ hm hn
  refine ⟨P,hP,hPK,hdis,hsep,hfour,hinv,hbnd,hlip,hmin,?_⟩
  rintro p hpp ⟨x,hx,hmargin,hminx⟩
  have hw (y) (hy : y ∈ S) (h : D S p y < E (2*d)) : y ∈ L := by
    apply hn p (hPK hpp)
    rw [mem_closedBall,dist_comm,← ENNReal.ofReal_le_ofReal_iff (by positivity),← edist_dist]
    exact (edist_le_intrinsicEDist S p y).trans h.le
  obtain ⟨a,b,δ,A,hδ,ha,hb,hab,hA,h0,_,hinj,hfan⟩ :=
    flux_fan hs hp ho hL hLU hw hd hk (hPK hpp).1 hpp
  have hf' : ∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxEnvelope S P d k y < ⊤ → fluxRadius S P d k y < 2*d →
      ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A (T,φ)).1 = y ∧ D S p y = E T := by
    intro y hne he hh hr
    obtain ⟨T,hT,φ,hφ,h,hD,_⟩ := hfan y hne he hh hr
    exact ⟨T,hT,φ,hφ,h,hD⟩
  refine ⟨a,b,δ,A,hδ,ha,hb,hab,hA,h0,hinj,hf',?_⟩
  refine hturn hs hp ho hstat (hPK.trans inter_subset_left) hpp
    (mem_ball_zero_iff.mp (hKU (hPK hpp).2).2) hL hLU hw ⟨hd,hd₁⟩ ⟨hk,hk'.trans hk₀'⟩
    hsmall.le hsep hfour (fun y h => ⟨(hbnd y h).1,(hbnd y h).2.2.1⟩) ?_
    hx hmargin hminx hδ ha hb hab hA h0 hinj hf'
  intro y hy hy'
  obtain ⟨C,hC,_,hu,ha,hm⟩ := hmin y hy hy'
  exact ⟨C,hC,hu,ha,hm⟩

end RemovableSingularityLean.IntrinsicFlux
