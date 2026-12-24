/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxBoundarySplit
public import RemovableSingularityLean.IntrinsicFlux.FluxFrames
import RemovableSingularityLean.IntrinsicFlux.FluxTestColumns
import RemovableSingularityLean.IntrinsicFlux.FluxFanNormal
import RemovableSingularityLean.IntrinsicFlux.FluxUnitNormal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Pointwise estimate on the inner boundary

§5. The radial velocity and its positive quarter turn
give an admissible frame. The angular derivative of the normal is
bounded by curvature times the speed of the core circle.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Filter Topology MeasureTheory Metric RemovalCriteria LocalGeometry OneSidedCurvature
open scoped Real RealInnerProductSpace

local notation "Q" => ℝ × ℝ
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "D" => fderiv ℝ

theorem flux_core_value {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hd' : d ≤ 1/8) (hk : 0 < k) (hK : K ⊆ ball (0 : E3) (1/4))
    (hsel : FluxTurnSelection S V K H d k P A T)
    {p : E3} (hp : p ∈ fluxContributing S P V d k)
    {ν : E3 → E3} (hν : ∀ x ∈ S ∩ closedBall (0 : E3) (1/2), ContinuousWithinAt ν S x ∧
      ∀ᶠ y in 𝓝[S] x, euclideanUnitNormal S y (ν y))
    (f : E3 → ℝ) {B : Data → Cov} {M : ℝ} (hM : ∀ z ∈ fluxFrames, ‖B z‖ ≤ M) :
    let l := k * cappedRadius S d p / 20
    let γ := fun θ => (A p (l,θ)).1
    ∀ θ ∈ Ioc (-π) π, |fluxBoundaryValue (A p) ν B f (fun _ => l) θ| ≤
      f (γ θ) ^ 2 * (M * (gapBaseCurvature S (γ θ) * ‖deriv γ θ‖)) := by
  intro l γ θ hθ
  obtain ⟨hflow,_,_,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel hp
  obtain ⟨_,hPK,_,_,_,_,_,_,_,_,_,_,_,_,_,hfan,_⟩ := hsel
  obtain ⟨a,b,δ,hδ,_,_,_,hA,h0,_⟩ := (hfan p hp).1
  have hh : ‖p‖ < 1 / 4 := mem_ball_zero_iff.mp (hK (hPK hp.1).2)
  have hl : 0 < l := div_pos (mul_pos hk (cappedRadius_pos hs hd (hPK hp.1).1)) (by norm_num)
  have hu := (ht θ (Ioc_subset_Icc_self hθ)).1
  have hlt : l ∈ Ioo 0 (2*d) :=
    ⟨hl, (le_mul_of_one_le_left hl.le one_le_two).trans_lt (hu.1.trans_lt hu.2)⟩
  let q := (l,θ)
  let X := fun z => (A p z).1
  let N := ν ∘ X
  obtain ⟨hx,hN⟩ := flux_fan_normal (q := q) hs hν hδ hd' hh hA
    (fun φ => congrArg Prod.fst (h0 φ)) hlt
  have hX : DifferentiableAt ℝ X q := (hflow l hlt θ).2.fst.differentiableAt one_ne_zero
  have hm : ∀ᶠ z in 𝓝 q, X z ∈ S :=
    (continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hlt)).mono
      fun z hz => (hflow _ hz z.2).1.1
  have hcol := ((flux_test_columns (f := fun _ => 0) hs hX hm (hν _ hx)
    (differentiableWithinAt_const _)).2 (0,1)).2
  have hz : HasDerivAt (fun φ => (l,φ)) (0,1) θ :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hγ : HasDerivAt γ (D X q (0,1)) θ := hX.hasFDerivAt.comp_hasDerivAt θ hz
  have hn : HasDerivAt (fun φ => N (l,φ)) (D N q (0,1)) θ :=
    (hN.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ hz
  let z := ((X q,N q),fluxOrientedFrame (N q) (A p q).2)
  have hmem : z ∈ fluxFrames := by
    obtain ⟨g,hg,he⟩ := flux_normal_chart hs hx.1 (hν _ hx).1 (hν _ hx).2
    have hu := (hflow l hlt θ).1
    have ho := (flux_unit_normal hs hg hu
      ((isOpen_Ioo.eventually_mem hlt).mono fun _ ht => (hflow _ ht θ).1.1)).1
    have heq : N q = gapLocalNormal g (X q) := he.self_of_nhdsWithin hx.1
    have hn' : ‖N q‖ = 1 := heq ▸ (gap_local_normal_eventually hg).self_of_nhds.2.1
    have hf := flux_oriented_frame hn' hu.2.1 (by rw [heq]; exact ho)
    exact flux_frames_mem hx.2 hn' hf.1 hf.2
  change |(f (γ θ) ^ 2 • B z) (deriv (fun φ => N (l,φ)) θ)| ≤ _
  rw [hn.deriv, hγ.deriv, smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (((B z).le_opNorm _).trans
    (mul_le_mul (hM z hmem) hcol (norm_nonneg _) ((norm_nonneg _).trans (hM z hmem))))
    (sq_nonneg _)

end RemovableSingularityLean.IntrinsicFlux
