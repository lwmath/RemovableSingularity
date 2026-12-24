/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeWallRemainder
public import RemovableSingularityLean.OneSidedCurvature.TubeWallLarge
import RemovableSingularityLean.OneSidedCurvature.TubeWallIterSplit
import RemovableSingularityLean.OneSidedCurvature.TubeWallIterScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One restriction and removal in the wall estimate

§4. Combine the hit on the original surface with the
weighted radius tail at 6ρ. The new surface is used only on the
left side of the estimate. The power is independent of the margins.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3

open Metric RemovalCriteria
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem tube_wall_iter_cost {b M A p η δ : ℝ} (hb : b ∈ Ioc (0 : ℝ) (1 / 4))
    (hM : 1 ≤ M) (hA : 0 < A) (hp : 0 < p) (hη : η ∈ Ioc (0 : ℝ) 1)
    (hd : δ ∈ Ioo (0 : ℝ) (1 / 4)) (hsmall : p * δ < η / 8) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ {S K : Set E3} {e : E3}
      {i : Plane →ₗᵢ[ℝ] E3} {h : E3 → ℝ} {D D₀ : Set Plane} {d ρ τ V Z : ℝ},
    let P := i.toContinuousLinearMap.adjoint
    let T := tubeWallRemainder S P h D₀ Z
    let f := fun x => E ((h x + τ) ^ (-p))
    ‖e‖ = 1 → (∀ v, ⟪e,v⟫ = 0 ↔ ∃ z, i z = v) →
    ρ ∈ Ioc (0 : ℝ) ε → 0 < τ → ρ ^ 2 ≤ Z → μ S ≤ E V →
    (∀ x ∈ S, 0 < h x) → (∀ x ∈ S, P x ∈ ball 0 1) → IsOpen D₀ → D₀ ⊆ D →
    (∀ y ∈ S, P y ∈ cthickening ρ D → h y ≤ M * ρ ^ 2 → y ∈ K) →
    ((∀ y ∈ S, P y ∈ D → ρ ≤ cappedRadius S d y → h y ≤ ρ ^ 2 →
        tubeWallPatch S e P h d (ρ * b) M y) ∧
      ∀ (k : ℕ) (J : ℝ) (x : Plane),
        let A := tubeWallDomain S e P h d (2 * ρ) (ρ ^ 2) D k
        let A' := tubeWallDomain S e P h d (4 * ρ) (ρ ^ 2 / J) D k
        let u := tubeWallLift S e P k
        M < J → ¬ D₀ ⊆ A → x ∈ A' ∩ D₀ →
        ∀ a : ℝ, (ρ ^ 4) ^ (-δ) * h (u x) < a →
        ∃ y ∈ frontier A' ∩ D, h (u y) < a ∧ u y ∈ S ∧ P (u y) = y ∧
          tubeRank S e P (u y) = (k : ENat) + 1 ∧ 4 * ρ ≤ cappedRadius S d (u y) ∧
          h (u y) ≤ ρ ^ 2 / J ∧ (cappedRadius S d (u y) = 4 * ρ ∨ h (u y) = ρ ^ 2 / J)) →
    (∫⁻ x in {x ∈ S ∩ K | cappedRadius S d x < 6 * ρ}, f x ∂μ) ≤
      E (A * (6 * ρ) ^ (2 + η)) * (∫⁻ x in S, f x ∂μ) →
    (∫⁻ x in T, f x ∂μ) ≤ E (C * (ρ ^ 4) ^ (η / 8)) * (∫⁻ x in S, f x ∂μ) +
      E ((ρ ^ 4) ^ (-p)) * E V := by
  obtain ⟨a,c,ha,hc,hlarge⟩ := tube_wall_large hb
  have hM' := zero_lt_one.trans_le hM
  obtain ⟨C,hC,hscale⟩ := tube_wall_iter_scale ha hc (show 0 < 4 * M by positivity)
    hA hp hη hd.1 hsmall
  let J := M + 1
  have hJ : M < J := lt_add_one M
  obtain ⟨ε,hε,hs⟩ := tube_wall_survive_scale hd (hM'.trans hJ)
  refine ⟨C,hC,ε,hε,?_⟩
  intro S K e i h D D₀ d ρ τ V Z P T f he hi hρ hτ hZ hV hpos hproj ho hD hcover
    hpair htail
  obtain ⟨hpatch,hhit⟩ := hpair
  obtain ⟨hW,hW'⟩ := hs hρ
  have hρ' := hρ.1
  have h₁ : ρ ∈ Ioc (0 : ℝ) 1 := ⟨hρ.1,hρ.2.trans hε.2⟩
  have ht : T ⊆ S := fun _ hx => hx.1.1
  have hk (x) (hx : x ∈ T) (hh : h x ≤ ρ ^ 4) : x ∈ K := by
    refine hcover x (ht hx) (self_subset_cthickening _ (hD hx.1.2.1)) (hh.trans ?_)
    exact (pow_le_pow_of_le_one hρ'.le h₁.2 (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_left (sq_nonneg _) hM)
  let L := {x ∈ T | h x ≤ ρ ^ 4 ∧ 4 * ρ < cappedRadius S d x}
  have hnot (k : ℕ) (hk : ∃ x ∈ L, tubeRank S e P x = (k : ENat) + 1) :
      ¬ D₀ ⊆ tubeWallDomain S e P h d (2 * ρ) (ρ ^ 2) D k := by
    obtain ⟨x,hx,hkx⟩ := hk
    exact tube_wall_not_whole he hi hρ.1 (mul_pos hρ.1 hb.1) ho hD hZ hpatch hx.1 hkx
  have hL := hlarge he hi hρ.1 hM hJ hW hW' hτ hp hpos hD
    (fun x (hx : x ∈ L) => ⟨ht hx.1,hproj x (ht hx.1),hx.1.1.2.1,hx.2.2,hx.2.1⟩)
    hnot hcover hpatch (fun k x => hhit k J x hJ)
  have h := tube_wall_iter_split hρ.1 hτ hp hA (by positivity :
    0 < a * (4 * M * (ρ ^ 4) ^ (-δ)) ^ p / (c * ρ ^ 2)) ht hV hk hL htail
  exact h.trans (add_le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (hscale ρ h₁)) _) _)


end RemovableSingularityLean.OneSidedCurvature
