/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPolarError
public import RemovableSingularityLean.IntrinsicFlux.FluxLastTie
import Mathlib.Tactic.Linarith

/-!
# The radial integral ends at the first tie

§5. On every contributing fan the last
minimizing time is the first interface. The radial bound for the
actual surface divergence holds on the whole interval up to this tie.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "R" => cappedRadius

open Filter Topology
open scoped RealInnerProductSpace ContDiff Real
local notation "Q" => ℝ × ℝ

open scoped NNReal
local notation "B" => Metric.ball (0 : E3) 1

theorem flux_turn_direction {S U P : Set E3} {p a b : E3} {d k δ θ H : ℝ} {A : Q → E3 × E3}
    (hs : embedded_surface S) (hp : proper_in S U) (ho : IsOpen U)
    (hδ : 0 < δ) (hA : MassFlowOn S A (Ioo (-δ) (2*d)))
    (h0 : ∀ φ, A (0,φ) = (p,rayDirection a b φ))
    (hinj : InjOn (rayDirection a b) (Ioc (-π) π))
    (hθ : θ ∈ Ioc (-π) π)
    (hPS : P ⊆ S) (hp' : p ∈ P) (hk : 0 < k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q)
    (hfan : ∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y →
      fluxEnvelope S P d k y < ⊤ → fluxRadius S P d k y < 2*d →
      ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A (T,φ)).1 = y ∧ D S p y = E T)
    (hreg : ∀ q : Q, q.1 ∈ Ioo 0 (2*d) →
      ∃ G : E3 → Q, G (A q).1 = q ∧ ContDiffAt ℝ 1 G (A q).1 ∧
        (∀ᶠ w in 𝓝 q, G (A w).1 = w) ∧ ContDiffAt ℝ 2 (fun y => (G y).1) (A q).1 ∧
        ∀ᶠ y in 𝓝[S] (A q).1, (G y).1 ∈ Ioo 0 (2*d) ∧ (A (G y)).1 = y ∧
          gapBaseGradient S (fun z => (G z).1) y = (A (G y)).2)
    (hmin : ∀ r ∈ Ico 0 (2*d), let x := (A (r,θ)).1
      x ∉ P → ∃ C : Set (E3 → ℝ), C.Finite ∧
        (∀ u ∈ C, ∀ w ∈ C, u x = w x → gapBaseGradient S u x = gapBaseGradient S w x → u = w) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧ fluxRadius S P d k y ≤ u y)
    {j m : ℝ → ℝ} (hd : 0 < d)
    (hj :
      let γ := fun t => (A (t,θ)).1
      let K := fun t => massGauss S (γ t)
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
                ∫ t in l..T, j t * ((deriv f t)^2 + (1 + q t ^ 2) * f t ^ 2)) :
    let s := fluxRadius S P d k
    let l := k * R S d p / 20
    let γ := fun t => (A (t,θ)).1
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
  intro s l γ
  obtain ⟨hjac,T,hT,hstop,hseg,hest⟩ := hj
  have hdiv := flux_cell_div (j := j) (m := m) hs hp ho hδ hA h0 hinj
    hT.2 hθ hPS hp' hk hsep hfan hreg (fun t h => by
      obtain ⟨a,b,c,e,_,f,_⟩ := hjac t h
      exact ⟨a,b,c,e,f⟩) hseg
    (fun t h => hmin t ⟨h.1.le,h.2.trans hT.2⟩)
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPS hp'))) (by norm_num)
  have ht := (mul_pos zero_lt_two hl).trans_le hT.1
  obtain ⟨hD,hact,hbound⟩ := hseg T (right_mem_Icc.mpr ht.le)
  refine ⟨?_,T,hT,hstop,flux_last_tie hs hp ho hδ hA h0 hinj ⟨ht,hT.2⟩ hθ hPS hp' hk
      hsep hfan hreg hstop hD hact hbound (hmin T ⟨ht.le,hT.2⟩),?_,?_,?_⟩
  · intro t h
    obtain ⟨a,b,c,_,_,f,_⟩ := hjac t h
    exact ⟨a,b,c,f⟩
  · exact fun t h => ⟨(hdiv t h).2.1,(hdiv t h).2.2.1⟩
  · intro t h
    have hh : t ∈ Ioo 0 (2*d) := ⟨h.1,h.2.trans hT.2⟩
    obtain ⟨_,_,_,hj,_,hj',_⟩ := hjac t ⟨h.1.le,hh.2⟩
    exact flux_polar_error hs hp ho hδ hA hh hj ((half_pos h.1).trans_le hj')
      (fun r hr => (hjac r ⟨hr.1.le,hr.2⟩).2.2.1)
      ((hstop t ⟨h.1.le,hh.2⟩).mpr h.2.le) (hdiv t h).2.2.2.2
  intro f L hf u q
  have he := flux_turn_integral (γ := γ) (s := s) (j := j) (m := m) hl
    (show l ≤ T by linarith only [hl,show 2*l ≤ T from hT.1])
    (fun t h => (hstop t ⟨h.1.le,h.2.trans hT.2⟩).mpr h.2.le)
    (fun t h => (hdiv t h).2.2.2.2) f
  unfold u
  rw [he]
  exact hest hf

end RemovableSingularityLean.IntrinsicFlux
