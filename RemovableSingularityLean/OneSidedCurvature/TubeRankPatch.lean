/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRank
public import RemovableSingularityLean.OneSidedCurvature.TubeSlabIntervening
import RemovableSingularityLean.OneSidedCurvature.TubeRankBelow
import RemovableSingularityLean.OneSidedCurvature.TubeRankWindow
import RemovableSingularityLean.OneSidedCurvature.WeightVariation
import RemovableSingularityLean.RemovalCriteria.LeafBarrier
import RemovableSingularityLean.OneSidedCurvature.TubeSlabGerm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constant rank of an upper graph

§4. Apply the slab estimate only below the upper
section, on a smaller open cylinder. Count on the original surface,
so that equal ranks on overlapping patches identify the same point.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open InnerProductSpace Metric RemovalCriteria
local notation "B" => ball (0 : E3) 1
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_rank_patch {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {R b C H : ℝ} (hR : 0 < R) (hb₀ : 0 < b) (hsum : R + b ≤ 1)
    (hC : 0 < C) (hH : 0 < H) (β : ℝ) :
    ∃ δ ∈ Ioc (0 : ℝ) 1,
    ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {i : Plane →ₗᵢ[ℝ] E3} {p : Plane} {ρ : ℝ} {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {u : Plane → E3},
      let h := graphHeight e w
      let P := i.toContinuousLinearMap.adjoint
      let D := ball p (ρ * R)
      let D₁ := ball p (ρ * (R + 3 * b))
      (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S →
      proper_in S (U ∩ {y | 0 < h y}) → (∀ x ∈ closure S ∩ U, h x ≠ 0) →
      stationary F S (U ∩ {y | 0 < h y}) → stable F S (U ∩ {y | 0 < h y}) →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) →
      ρ ∈ Ioc (0 : ℝ) δ → IsCompact K → cthickening (ρ * b) K ⊆ U ∩ ball 0 (1 / 4) →
      (∀ y ∈ S, P y ∈ ball p (ρ * R + ρ * b) → h y ≤ H * ρ ^ 2 → y ∈ K) →
      μ S ≤ E (C * ρ ^ (-β)) →
      ContinuousOn u D₁ →
      (∀ y ∈ D₁, u y ∈ S ∧ P (u y) = y ∧ u '' D₁ ∈ 𝓝[S] (u y)) →
      (∀ y ∈ D₁, h (u y) ≤ H * ρ ^ 2) →
      ∃ k : ℕ, ∀ y ∈ D, tubeRank S e P (u y) = (k : ENat) + 1 ∧
        ∀ᶠ z in 𝓝[S] (u y), tubeRank S e P z = (k : ENat) + 1 := by
  obtain ⟨δ,hδ,hslab⟩ := tube_slab_intervening hΛ hl hL hJ₀ hR hb₀ hsum hC hH β
  refine ⟨δ,hδ,?_⟩
  intro F hb hh hf hell hjoint
    i p ρ S U e w K u h P D D₁ hi ho hu he hw hd hm href hs hp₀ hmiss hstat₀ hstable₀ hor
    hfoot hρ hk hth hcover hμ hc hg hheight
  have hpos (x) (hx : x ∈ S) : 0 < h x := (hp₀.1 hx).2
  have hcont : ContinuousOn h U := fun z hz =>
    (graphHeight_jet_bounds he (hw z hz) (hd z hz) (hm z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨hp,hstat,hstable⟩ := weight_lower_face ho hcont hp₀ hmiss hstat₀ hstable₀
  let V := U ∩ P ⁻¹' D₁
  let T := {x ∈ S | P x ∈ D₁ ∧ ⟪e,x⟫ < ⟪e,u (P x)⟫}
  have hts : T ⊆ S := fun _ h => h.1
  have hv : IsOpen V := ho.inter (isOpen_ball.preimage P.continuous)
  have hvu : V ⊆ U := inter_subset_left
  obtain ⟨hsT,hpT,hstatT,hstableT,horT⟩ :=
    tube_rank_below ho hs hp hstat hstable hor he hi hc hg
  have hpe : P e = 0 := by
    apply i.injective
    rw [white_projection_split he hi,real_inner_self_eq_norm_sq,he,one_pow,one_smul,sub_self,map_zero]
  have hft (x) (hx : x ∈ T) : x + (-h x) • e ∈ V := by
    refine ⟨hfoot x hx.1,?_⟩
    change P (x + (-h x) • e) ∈ D₁
    rw [map_add,map_smul,hpe,smul_zero,add_zero]
    exact hx.2.1
  have hlow (x) (hx : x ∈ T) : h x ≤ H * ρ ^ 2 := by
    have hproj := congrArg i (hg _ hx.2.1).2.1
    rw [white_projection_split he hi,white_projection_split he hi] at hproj
    refine le_trans ?_ (hheight (P x) hx.2.1)
    change ⟪e,x⟫ - w (x - ⟪e,x⟫ • e) ≤ ⟪e,u (P x)⟫ - w (u (P x) - ⟪e,u (P x)⟫ • e)
    rw [hproj]
    exact sub_le_sub hx.2.2.le le_rfl
  obtain ⟨J,hj,hth',hsub⟩ := tube_rank_window (R := R) (white_projection_lipschitz i)
    hρ.1 hb₀ hk hth
  obtain ⟨hfin,v,hv',hcov⟩ := hslab hb hh hf hell hjoint hi hv (hvu.trans hu) he
    (fun z hz => hw z (hvu hz)) (fun z hz => hd z (hvu hz)) (fun z hz => hm z (hvu hz))
    (tube_slab_reference hvu href) hsT hpT hstatT hstableT horT hft hρ hj hth'
    (fun y hy hy' => hsub y (hcover y (hts hy) hy' (hlow y hy)) hy')
    (fun x hx => by rw [abs_of_pos (hpos x (hts hx))]; exact hlow x hx)
    ((measure_mono hts).trans hμ)
  have hdd : D ⊆ D₁ := ball_subset_ball (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity)) hρ.1.le)
  let A := {z ∈ T | P z = p}
  have hbetween (y) (hy : y ∈ D) (x) (hxy : P x = y) :
      x ∈ T ↔ x ∈ S ∧ ⟪e,x⟫ < ⟪e,u y⟫ := by
    change (x ∈ S ∧ P x ∈ D₁ ∧ ⟪e,x⟫ < ⟪e,u (P x)⟫) ↔ _
    rw [hxy]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hdd hy,h.2⟩⟩
  have hrank := tube_rank_section (D := D) he hi
    (fun y hy => ⟨(hg y (hdd hy)).1,(hg y (hdd hy)).2.1⟩) hbetween hfin hv' hcov
  refine ⟨A.ncard,?_⟩
  intro y hy
  refine ⟨hrank y hy,?_⟩
  have hpy : P (u y) ∈ D := (hg y (hdd hy)).2.1.symm ▸ hy
  filter_upwards [(hg y (hdd hy)).2.2,mem_nhdsWithin_of_mem_nhds
    (P.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hpy))] with z hz hpz
  obtain ⟨v,hv,rfl⟩ := hz
  exact hrank v ((hg v hv).2.1 ▸ (show P (u v) ∈ D from hpz))

end RemovableSingularityLean.OneSidedCurvature
