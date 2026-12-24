/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPatchCore
public import RemovableSingularityLean.IntrinsicFlux.FluxTurnDirection
import RemovableSingularityLean.IntrinsicFlux.FluxRegular
import RemovableSingularityLean.IntrinsicFlux.FluxStrip
import Mathlib.Tactic.Linarith

/-!
# Intrinsic turning estimate up to the first tie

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

theorem flux_turn_fan {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ H r : ℝ, 0 ≤ H ∧ 0 < r ∧ r ≤ 1/8 ∧
      ∀ {S U V P W : Set E3} {p x : E3} {d k : ℝ},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      P ⊆ S → p ∈ P → ‖p‖ < 1 / 4 → IsCompact W → W ⊆ U →
      (∀ y ∈ S, D S p y < E (2*d) → y ∈ W) →
      d ∈ Ioc (0 : ℝ) r → k ∈ Ioc (0 : ℝ) (1/128) → H * (2*d)^2 ≤ 1 / 8 →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) →
      (∀ p ∈ P, ∀ x ∈ S, D S p x ≤ E (4 * (k * R S d p)) →
        d / 2 ≤ R S d p * (1 + gapBaseCurvature S x) ∧
        R S d p * (1 + gapBaseCurvature S x) ≤ 2) →
      (∀ x ∈ S ∩ V, fluxEnvelope S P d k x < ⊤ ∧ fluxRadius S P d k x ≤ 5/4 * R S d x) →
      (∀ y ∈ S ∩ V, y ∉ P → ∃ C : Set (E3 → ℝ), C.Finite ∧
        (∀ u ∈ C, ∀ w ∈ C, u y = w y → gapBaseGradient S u y = gapBaseGradient S w y → u = w) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ z in 𝓝[S] y, fluxArrival S d k p u z) ∧
        ∀ᶠ z in 𝓝[S] y, (∃ u ∈ C, fluxRadius S P d k z = u z) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u z ∧ ‖gapBaseGradient S u z‖ = 1 ∧ fluxRadius S P d k z ≤ u z) →
      x ∈ S → Metric.closedBall x (13/4*d) ⊆ V → fluxEnvelope S P d k x = fluxCost S d k p x →
      ∀ {a b : E3} {δ : ℝ} {A : Q → E3 × E3}, 0 < δ → ‖a‖ = 1 → ‖b‖ = 1 → ⟪a,b⟫ = 0 →
      MassFlowOn S A (Ioo (-δ) (2*d)) → (∀ θ, A (0,θ) = (p,rayDirection a b θ)) →
      InjOn (rayDirection a b) (Ioc (-π) π) →
      (∀ y, y ≠ p → fluxEnvelope S P d k y = fluxCost S d k p y → fluxEnvelope S P d k y < ⊤ →
        fluxRadius S P d k y < 2*d →
        ∃ T ∈ Ioo 0 (2*d), ∃ φ ∈ Ioc (-π) π, (A (T,φ)).1 = y ∧ D S p y = E T) →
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
  have Hdata := flux_full_ray hl hb hh hf hell
  have Rdata := flux_regular_fans hl hb hh hf hell
  let H := Hdata.choose
  let r := Rdata.choose
  have hr' : r ≤ 1 / 8 := Rdata.choose_spec.2.1
  refine ⟨H,r,Hdata.choose_spec.1,Rdata.choose_spec.1,hr',?_⟩
  intro S U V P W p x d k hs hp ho hstat hPS hp' hpos hW hWU hw hd hk hsmall hsep hfour
    hbnd hmin hx hmargin hminx a b δ A hδ ha hb hab hA h0 hinj hf' s l
  have hv := flux_margin hd.1 hx hmargin hbnd hminx
  have hK (y) (hy : y ∈ S) (h : D S p y ≤ E d) : y ∈ W := hw y hy
    (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.1.le).mpr (by linarith only [hd.1])))
  have fam := Hdata.choose_spec.2 (P := P) (V := V) (A := A) hs hp ho hstat hPS hp' hpos hW hWU hK
    ⟨hd.1,hd.2.trans hr'⟩ hk hsmall hsep hfour hbnd hv hδ hA h0 ha hb hab
  let j₀ := fam.choose
  let m₀ := fam.choose_spec.choose
  refine ⟨j₀,?_⟩
  intro θ hθ
  have hi := Rdata.choose_spec.2.2 (A := A) hs hp ho hstat hpos hδ hd.1 hd.2 hA h0 ha hb hab
  have hmap : MapsTo (fun t => (A (t,θ)).1) (Ico 0 (2*d)) (S ∩ V) :=
    (flux_strip (S := S) (A := A) (V := V) (p := p) (P := P) (k := k) hd.1 hδ hA
      (fun φ => congrArg Prod.fst (h0 φ)) hv
      (fun y hy z hz => flux_radius_lipschitz (hbnd y hy).1 (hbnd z hz).1) θ).1
  exact flux_turn_direction (θ := θ) (P := P) (A := A) (H := H)
    (j := fun t => j₀ (t,θ)) (m := fun t => m₀ (t,θ))
    hs hp ho hδ hA h0 hinj hθ hPS hp' hk.1 hsep hf' hi
    (fun t h => hmin _ (hmap h)) hd.1 (fam.choose_spec.choose_spec θ).2.2.2.2

end RemovableSingularityLean.IntrinsicFlux
