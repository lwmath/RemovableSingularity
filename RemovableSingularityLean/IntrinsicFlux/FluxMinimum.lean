/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxCapture
import Mathlib.Tactic.Choose
import RemovableSingularityLean.IntrinsicFlux.FluxArrivalCenter

/-!
# Local finite minimum of the intrinsic radius

§5. Take the union of the finite branch families over the
selected centers. Each branch is the shifted time of an actual ray,
has unit tangential gradient, and dominates the minimum. At every
nearby point at least one branch realizes it.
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

theorem flux_local_minimum {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 8 ∧
      ∀ {S U K P : Set E3} {x : E3} {d k : ℝ},
      embedded_surface S → proper_in S U → IsOpen U → FluxPatchStationary F S →
      IsCompact K → K ⊆ U → (∀ p ∈ P, ∀ w ∈ S, D S p w < E (2*d) → w ∈ K) →
      P.Finite → P ⊆ S → (∀ p ∈ P, ‖p‖ < 1 / 4) → x ∈ S → x ∉ P →
      0 < k → 0 < d → d ≤ r →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → E (k * R S d p + k * R S d q) ≤ D S p q) →
      (∀ᶠ y in 𝓝[S] x, fluxEnvelope S P d k y < ⊤ ∧ fluxRadius S P d k y ≤ 5 / 4 * d) →
      ∃ C : Set (E3 → ℝ), C.Finite ∧ C.Nonempty ∧
        (∀ u ∈ C, ∀ v ∈ C, u x = v x → gapBaseGradient S u x = gapBaseGradient S v x → u = v) ∧
        (∀ u ∈ C, ∃ p ∈ P, ∀ᶠ y in 𝓝[S] x, fluxArrival S d k p u y) ∧
        ∀ᶠ y in 𝓝[S] x, (∃ u ∈ C, fluxRadius S P d k y = u y) ∧
          ∀ u ∈ C, ContDiffAt ℝ 2 u y ∧ ‖gapBaseGradient S u y‖ = 1 ∧ fluxRadius S P d k y ≤ u y := by
  obtain ⟨r,hr,hr',hprof⟩ := flux_center_profiles hl hb hh hf hell
  refine ⟨r,hr,hr',?_⟩
  intro S U K P x d k hs hp ho hstat hK hKU hm hP hPS hpos hx hx' hk hd hd' hsep hw
  choose! A hfin huniq harr hcov using fun p h =>
    hprof hs hp ho hstat hK hKU (hm p h) h (hPS h) (hpos p h)
      (show x ≠ p from fun he => hx' (he.symm ▸ h)) hk hd hd'
  let C := ⋃ p ∈ P, A p
  have hc : C.Finite := hP.biUnion hfin
  have he : ∀ᶠ y in 𝓝[S] x, ∃ u ∈ C, fluxRadius S P d k y = u y := by
    filter_upwards [hw,nhdsWithin_le_nhds ((eventually_all_finite hP).mpr hcov)] with y hy hcy
    obtain ⟨p,hp,_,he⟩ := flux_realize hP hy.1
    obtain ⟨u,hu,hu'⟩ := hcy p hp he hy.1 hy.2
    exact ⟨u,mem_iUnion₂.mpr ⟨p,hp,hu⟩,hu'⟩
  obtain ⟨u,hu,_⟩ := he.self_of_nhdsWithin hx
  refine ⟨C,hc,⟨u,hu⟩,?_,?_,he.and ((eventually_all_finite hc).mpr ?_)⟩
  · intro f hf' g hg' hval hgrad
    obtain ⟨p,hp',hf⟩ := mem_iUnion₂.mp hf'
    obtain ⟨q,hq',hg⟩ := mem_iUnion₂.mp hg'
    have h := flux_arrival_center hs hp ho hPS hd hk hsep hp' hq'
      ((harr p hp' f hf).2.self_of_nhdsWithin hx)
      ((harr q hq' g hg).2.self_of_nhdsWithin hx) hval hgrad
    subst q
    exact huniq p hp' f hf g hg hval hgrad
  · intro f hf'
    obtain ⟨p,hp,hf⟩ := mem_iUnion₂.mp hf'
    exact ⟨p,hp,(harr p hp f hf).2⟩
  intro f hf'
  obtain ⟨p,hp,hf⟩ := mem_iUnion₂.mp hf'
  obtain ⟨hcf,haf⟩ := harr p hp f hf
  filter_upwards [haf,nhdsWithin_le_nhds (hcf.eventually (by simp))] with y hy hcy
  obtain ⟨hbound,hpos,hunit⟩ := flux_arrival_bound hs hd hk hp (hPS hp) hy
  refine ⟨hcy,hunit,?_⟩
  simpa only [fluxRadius, ENNReal.toReal_ofReal hpos.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end RemovableSingularityLean.IntrinsicFlux
