/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandMomentCellTaper
public import RemovableSingularityLean.IntrinsicFlux.FluxAdjustedRadius
import RemovableSingularityLean.IntrinsicFlux.FluxCoreBranch
import RemovableSingularityLean.IntrinsicFlux.FluxExteriorRays
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The truncation leaves the test unchanged on the closed cores

§7. Near the center the logarithmic correction is zero.
In the rest of the core both taper factors are one, also across
the boundary of the core.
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

local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3

private theorem band_moment_cell_plateau {l t T : ℝ} (hl : 0 < l)
    (ht : 3*l/8 ≤ t) (hT : 3*l/4 ≤ T-t) (n : ℕ) :
    bandMomentTaper l n T t = 1 := by
  have h₁ : 3/4 ≤ 2*t/l := (le_div_iff₀ hl).mpr (by linarith only [ht])
  have h₂ : 3/4 ≤ (((n:ℝ)+1)/l)*(T-t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have hu : 0 ≤ T-t := le_trans (by positivity) hT
    linarith only [hT,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hu]
  rw [bandMomentTaper,flux_radius_cut.2.2.2.1 _ h₁,flux_radius_cut.2.2.2.1 _ h₂,one_mul]

theorem band_moment_cell_core (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T) {u : ℕ → E3 → ℝ}
    (hu : ∀ n, ∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ),
      u n (A p (t,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) t)
    {x : E3} (hx : x ∈ S) (hbuf : closedBall x (13/4*d) ⊆ V)
    (hnot : x ∉ fluxOmega S P d k) (F : E3 → E3 → ℝ) :
    fluxAdjustedRadius F S P d k =ᶠ[𝓝[S] x] fluxRadius S P d k ∨
      ∀ n, u n =ᶠ[𝓝[S] x] fun _ => 1 := by
  have h : ¬ ∀ p ∈ P, E (k * R S d p / 20) < intrinsicEDist S p x :=
    fun hu => hnot ⟨hx,hu⟩
  push Not at h
  obtain ⟨p,hp,hD⟩ := h
  let l := k * R S d p / 20
  let t := fun y => (intrinsicEDist S p y).toReal
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp).1)) (by norm_num)
  have ht : t x ≤ l := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hD).trans_eq
    (ENNReal.toReal_ofReal hl.le)
  have hc : ContinuousWithinAt t S x :=
    (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD)).comp_continuousWithinAt
      (mass_distance_continuous hs p x hx)
  rcases lt_or_ge (t x) (l/2) with hlt|hge
  · left
    filter_upwards [flux_core_weight_local hs hd hk hsel hx hp hD,
      hc.eventually (gt_mem_nhds hlt)] with y hy hy'
    have hw : fluxCoreWeight S P d k y = 0 := hy.trans (flux_radius_cut.2.2.1 _
      ((div_le_iff₀ hl).mpr (by change t y < l/2 at hy';change t y ≤ _;linarith only [hy'])))
    simp only [fluxAdjustedRadius,hw,zero_mul,exp_zero,mul_one]
  right
  have ha := flux_core_active hs hd hk hsel hx hp hD
  have hp' : p ∈ fluxContributing S P V d k := ⟨hp,x,hx,hbuf,(ha.self_of_nhdsWithin hx).1⟩
  have hfan := hsel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp'
  have hv : V ∈ 𝓝[S] x :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds x (by positivity)) hbuf)
  have hn : ∀ᶠ y in 𝓝[S] x, t y ∈ Ioo (3*l/8) (5*l/4) :=
    hc.eventually (isOpen_Ioo.eventually_mem
      ⟨by linarith only [hge,hl],by linarith only [ht,hl]⟩)
  intro n
  filter_upwards [ha,hn,self_mem_nhdsWithin,hv] with y hy ht' hyS hyV
  have hne : y ≠ p := by
    intro he
    have hz : t y = 0 := by unfold t; rw [he,intrinsicEDist_self (hsel.2.1 hp).1,ENNReal.toReal_zero]
    linarith only [hl,hz,ht'.1]
  have hb := hsel.2.2.2.2.2.2.1 y ⟨hyS,hyV⟩
  obtain ⟨r,hr,θ,hθ,he,hD'⟩ := hfan.2.1 y hne hy.1 hb.1 hb.2.2.2.2
  have he' : t y = r := (congrArg ENNReal.toReal hD').trans (ENNReal.toReal_ofReal hr.1.le)
  rw [he'] at ht'
  have hT : 2*l ≤ T p θ := (hfan.2.2.2.2 θ hθ).1.1
  rw [← he,hu n p hp' θ hθ r ⟨hr.1,by linarith only [ht'.2,hT,hl]⟩]
  exact band_moment_cell_plateau hl ht'.1.le (by linarith only [ht'.2,hT]) n

theorem band_moment_cell_exterior (hs : embedded_surface S) (hd : 0 < d) (hk : 0 < k)
    (hsel : FluxTurnSelection S V K H d k P A T) {u : ℕ → E3 → ℝ}
    (hu : ∀ n, ∀ p ∈ fluxContributing S P V d k, ∀ θ ∈ Θ, ∀ t ∈ Ioo 0 (T p θ),
      u n (A p (t,θ)).1 = bandMomentTaper (k * R S d p / 20) n (T p θ) t) :
    ∀ᵐ x ∂(μ).restrict (fluxOmega S P d k),
      closedBall x (13/4*d) ⊆ V → ∀ᶠ n in atTop, u n x = 1 := by
  filter_upwards [flux_exterior_rays hs hd hk hsel] with x hx hbuf
  obtain ⟨p,hp,θ,hθ,t,ht,rfl⟩ := hx hbuf
  let l := k * R S d p / 20
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hsel.2.1 hp.1).1)) (by norm_num)
  have hu' : 3/4 ≤ 2*t/l := (le_div_iff₀ hl).mpr (by
    have ht' : l < t := ht.1
    linarith only [ht',hl])
  obtain ⟨N,hN⟩ := exists_nat_gt (l/(T p θ-t))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h₁ : 3/4 ≤ (((n:ℝ)+1)/l)*(T p θ-t) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    have hpos := sub_pos.mpr ht.2
    have h₂ := (div_lt_iff₀ hpos).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith only [h₂,hl,hpos]
  rw [hu n p hp θ hθ t ⟨hl.trans ht.1,ht.2⟩,bandMomentTaper,
    flux_radius_cut.2.2.2.1 _ hu',flux_radius_cut.2.2.2.1 _ h₁,one_mul]

end RemovableSingularityLean.Weights
