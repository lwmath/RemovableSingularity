/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowFamily
import RemovableSingularityLean.OneSidedCurvature.MassFanReach
import Mathlib.Tactic.Linarith

/-!
# Short rays on the core annulus

§5. The short unit geodesics of the given fan lie
in a tangent disk with small scaled Hessian. They minimize up to
twice the core radius, uniformly in the angle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology LocalGeometry OneSidedCurvature
open scoped ENNReal

local notation "E" => ENNReal.ofReal
local notation "R" => cappedRadius
local notation "D" => intrinsicEDist

theorem flux_reach {S K : Set E3} {p : E3} {d k δ : ℝ} {A : ℝ × ℝ → E3 × E3}
    (hs : embedded_surface S) (hp : p ∈ S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hd : d ∈ Ioc (0 : ℝ) (1 / 8)) (hk : k ∈ Ioc (0 : ℝ) (1 / 128))
    (hm : ∀ x ∈ S, D S p x ≤ E d → x ∈ K) (hδ : 0 < δ)
    (hA : MassFlowOn S A (Ioo (-δ) (2 * d))) (h0 : ∀ θ : ℝ, (A (0, θ)).1 = p) :
    let l := k * R S d p / 20
    ∀ t ∈ Icc 0 (2 * l), ∀ θ : ℝ, D S p (A (t, θ)).1 = E t := by
  intro l
  let L := R S d p / 2
  have hr := cappedRadius_pos hs hd.1 hp
  have hL : 0 < L := half_pos hr
  have hLd : L ≤ d := (half_le_self hr.le).trans (cappedRadius_le_cap hd.1.le S p)
  have hL' := hLd.trans (hd.2.trans (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have hi (x) (hx : x ∈ S) (h : D S p x < E L) : x ∈ K :=
    hm x hx (h.le.trans (ENNReal.ofReal_le_ofReal hLd))
  have ha (x) (hx : x ∈ S) (h : D S p x < E L) : L * gapBaseCurvature S x ≤ 1 := by
    have hc := gapBaseCurvature_le_of_intrinsicEDist_le_half hs hd.1 hp hx h.le
    unfold L
    linarith only [(le_div_iff₀ hr).mp hc]
  obtain ⟨i, u, hdisk⟩ := exists_uniform_tangent_disk hs hp hK hKS hL hL' zero_le_one hi ha
  have hsmall := (tangentFraction_small (C := 1) zero_le_one hL hL').2.2
  have hlt : 2 * l < tangentFraction 1 * L := by
    unfold l L tangentFraction
    linarith only [mul_le_mul_of_nonneg_right hk.2 hr.le, hr]
  have htd : 2 * l < 2 * d := by
    unfold l
    linarith only [mul_le_mul_of_nonneg_right hk.2 hr.le, hr, cappedRadius_le_cap hd.1.le S p]
  intro t ht θ
  rcases ht.1.eq_or_lt with he | hpos
  · rw [← he, h0, intrinsicEDist_self hp, ENNReal.ofReal_zero]
  refine mass_tangent_reach (γ := fun r => (A (r, θ)).1) (V := fun r => (A (r, θ)).2)
    hdisk hsmall hpos (ht.2.trans_lt hlt) (h0 θ) ?_
  intro s h
  exact (isOpen_Ioo.eventually_mem (show s ∈ Ioo (-δ) (2 * d) from
    ⟨(neg_lt_zero.mpr hδ).trans_le h.1, (h.2.trans ht.2).trans_lt htd⟩)).mono
    fun _ hu => (hA _ hu θ).1

end RemovableSingularityLean.IntrinsicFlux
