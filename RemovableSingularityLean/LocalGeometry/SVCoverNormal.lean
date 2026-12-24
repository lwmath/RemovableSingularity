/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.SVAtlas
public import RemovableSingularityLean.RemovalCriteria.CofactorVariation
public import RemovableSingularityLean.FiniteGenus.MovingNormal
import RemovableSingularityLean.LocalGeometry.JOTranslateFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A continuous orientation is locally C¹ in surface coordinates

§2. Two unit normals to an immersed chart agree when their
inner product is positive. Apply this to a smooth local normal and
the prescribed continuous field, with matching signs at the center.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Metric InnerProductSpace RemovalCriteria FiniteGenus
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => fderiv ℝ
variable {S W : Set E3} {N : E3 → E3} {X : Plane → E3} {n y : E3} {x : Plane}

theorem sv_cover_tangent (hm : ∀ᶠ u in 𝓝 x, X u ∈ S)
    (hc : ContDiffAt ℝ 2 X x) (hn : euclideanUnitNormal S (X x) n) (v : Plane) :
    ⟪n, D X x v⟫ = 0 := by
  obtain ⟨_, f, hf, ho⟩ := hn
  apply ho
  have hd : ContDiffAt ℝ 1 f (X x) := contMDiffAt_iff_contDiffAt.mp hf.1
  have he : f ∘ X =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hm, hc.continuousAt.eventually hf.2.2] with z hz he'
    exact he'.mp hz
  have h := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hc.differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he)) v

private theorem sv_unit_eq {m : E3} (hc : ContDiffAt ℝ 2 X x)
    (hi : Function.Injective (D X x)) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (ht : ∀ v, ⟪n, D X x v⟫ = 0) (hu : ∀ v, ⟪m, D X x v⟫ = 0)
    (hp : 0 < ⟪n, m⟫) : m = n := by
  have hT (i) := ht (b i)
  obtain ⟨_, hy, hd⟩ := jo_dual hc hi hT
  have hswap (i j) : ⟪D X x (b i), joDual X j x⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm]
    simpa only [eq_comm] using hd j i
  have h := jo_dual_expand hn hy hT hswap m
  have hz (i) : ⟪D X x (b i), m⟫ = 0 := by rw [real_inner_comm, hu]
  simp only [hz, zero_smul, Finset.sum_const_zero] at h
  have he := sub_eq_zero.mp h.symm
  have ha : ⟪n, m⟫ = 1 := by
    have hh := congrArg norm he
    rw [hm, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hp, mul_one] at hh
    exact hh.symm
  rw [ha, one_smul] at he
  exact he

theorem sv_cover_normal (hs : embedded_surface S)
    (hN : ContinuousOn N (S ∩ W)) (hn : ∀ z ∈ S ∩ W, euclideanUnitNormal S z (N z))
    (h : normal_chart S y n X) (hm : ∀ᶠ x in 𝓝 0, X x ∈ S ∩ W)
    (hi : ∀ᶠ x in 𝓝 0, Function.Injective (D X x)) :
    ContDiffAt ℝ 1 (N ∘ X) 0 := by
  have hc := h.2.2.1
  have hS := h.2.2.2.1
  have hn₀ := hn _ hm.self_of_nhds
  have ht := sv_cover_tangent hS hc hn₀
  have hor : normal_chart S y (N (X 0)) X := by
    rcases h.unit_normal_sign hn₀.1 ht with he | he
    · rw [he]
      exact h
    · rw [he]
      exact h.neg
  obtain ⟨ν, hν₀, hν, hνn, hνt⟩ := hor.oriented_normal hs
  have hcont : ContinuousAt (N ∘ X) 0 :=
    (hN _ hm.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt, hm⟩)
  have hp : ∀ᶠ x in 𝓝 0, 0 < ⟪ν x, N (X x)⟫ := by
    have hh : 0 < ⟪ν 0, (N ∘ X) 0⟫ := by
      rw [hν₀, Function.comp_apply, real_inner_self_eq_norm_sq, hn₀.1, one_pow]
      exact one_pos
    exact (hν.continuousAt.inner hcont).eventually (lt_mem_nhds hh)
  apply hν.congr_of_eventuallyEq
  filter_upwards [hm, hS.eventually_nhds, hc.eventually (by simp), hi, hνn, hνt, hp]
    with x hmx hSx hcx hix hnx htx hpx
  exact sv_unit_eq hcx hix hnx (hn _ hmx).1 htx (sv_cover_tangent hSx hcx (hn _ hmx)) hpx

end RemovableSingularityLean.LocalGeometry
