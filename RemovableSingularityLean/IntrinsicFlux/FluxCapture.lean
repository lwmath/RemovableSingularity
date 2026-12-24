/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxProfiles
public import RemovableSingularityLean.IntrinsicFlux.FluxRegular
import Mathlib.Tactic.Linarith

/-!
# Capturing all nearby minima from a center

§5. The same collection of C² branches captures the minimum
whenever the center is active at a nearby point. This also covers
centers with no minimizing path to the original point.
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

local notation "B" => Metric.ball (0 : E3) 1

theorem flux_center_profiles {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧
      ∀ {S U K P : Set E3} {p x : E3} {d k : ℝ},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      IsCompact K → K ⊆ U → (∀ w ∈ S, D S p w < E (2*d) → w ∈ K) →
      p ∈ P → p ∈ S → ‖p‖ < 1 / 4 → x ≠ p → 0 < k → 0 < d → d ≤ r →
      ∃ C : Set (E3 → ℝ), C.Finite ∧
        (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
        (∀ u ∈ C, ContDiffAt ℝ 2 u x ∧ ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝 x, fluxEnvelope S P d k y = fluxCost S d k p y →
          fluxEnvelope S P d k y < ⊤ → fluxRadius S P d k y ≤ 5 / 4 * d →
          ∃ u ∈ C, fluxRadius S P d k y = u y := by
  obtain ⟨r,hr,hr',hreg⟩ := flux_regular_fans hl hb hh hf hell
  refine ⟨r,hr,hr',?_⟩
  intro S U K P p x d k hs hp ho hstat hK hKU hm hP hps hpos hne hk hd hd'
  obtain ⟨a,b,δ,A,hδ,ha,hb',hab,hA,h0,_,hinj,hfan⟩ :=
    flux_fan hs hp ho hK hKU hm hd hk hps hP
  obtain ⟨C,hC,huniq,harr,hcov⟩ := flux_profiles (k := k) hs hp ho hd hne hδ hA h0 hinj
    (hreg hs hp ho hstat hpos hδ hd hd' hA h0 ha hb' hab)
  refine ⟨C,hC,huniq,harr,?_⟩
  filter_upwards [hcov,flux_range (P := P) hd hk hs hps hne,
    isOpen_ne_fun continuous_id continuous_const |>.eventually_mem hne] with y hy hrect hne'
  intro hmin hfin hr
  obtain ⟨T,hT,θ,hθ,he,hD,_⟩ := hfan y hne' hmin hfin (by linarith only [hr,hd])
  obtain ⟨u,hu,hu'⟩ := hy (T,θ) (hrect hmin hr T hT θ hθ hD) he
  exact ⟨u,hu,(flux_length hd hk hs hps hmin hT.1.le hD).trans hu'.symm⟩

end RemovableSingularityLean.IntrinsicFlux
