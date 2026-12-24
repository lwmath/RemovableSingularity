/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxHitDiameter

/-!
# Measurable jumps between consecutive level arcs

§5. Use the two stopping angles at a matched
corner. The split at the angular seam is excluded. On regular
levels there is at most one matching successor.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

open MeasureTheory Metric Filter Topology FiniteGenus
open scoped ENNReal
local notation "E" => ENNReal.ofReal

local notation "Q" => ℝ × ℝ
local notation "Data" => (E3 × E3) × (Fin 2 → E3)
local notation "Cov" => E3 →L[ℝ] ℝ
local notation "D" => fderiv ℝ

/-- Terminal velocity at an interior angle, extended by zero. -/
@[expose] noncomputable def fluxHitVector (A : E3 → Q → E3 × E3)
    (T : E3 → ℝ → ℝ) (p : E3) : ℝ → E3 :=
  (Ioo (-π) π).indicator (fun θ => (fluxEndpoint A T (p,θ)).2)

/-- The jump seen at the end of one positive arc, set to zero at the seam. -/
@[expose] noncomputable def fluxHitJump {Z : Set E3} (A : E3 → Q → E3 × E3)
    (T : E3 → ℝ → ℝ) (ε : Z → ℝ) (b c L : ↥Z × ℕ → ℝ → ℝ)
    (g : ↥Z × ℕ → Q → E3) (r : ℝ) (i : ↥Z × ℕ) : ℝ≥0∞ :=
  ∑' j, {t | FluxArcNext L g t i j ∧ c i t ≠ π}.indicator
    (fun t => E ‖fluxHitVector A T i.1 (ε i.1*c i t) -
      fluxHitVector A T j.1 (ε j.1*b j t)‖) r

theorem flux_hit_jump_measurable {S U V K P : Set E3} {H d k : ℝ} {A : E3 → Q → E3 × E3}
    {T : E3 → ℝ → ℝ} (hs : embedded_surface S) (hproper : proper_in S U) (ho : IsOpen U)
    (hd : 0 < d) (hk : 0 < k) (hsel : FluxTurnSelection S V K H d k P A T)
    {ν : E3 → E3} {ε : ↥(fluxContributing S P V d k) → ℝ} {a : ↥(fluxContributing S P V d k) → ℝ → ℝ ≃o ℝ}
    {b c L : ↥(fluxContributing S P V d k) × ℕ → ℝ → ℝ}
    {g : ↥(fluxContributing S P V d k) × ℕ → Q → E3}
    (ha : FluxLevelArcs S V P d k ν A T ε a b c L g)
    (i : ↥(fluxContributing S P V d k) × ℕ) :
    Measurable (fun r => fluxHitJump A T ε b c L g r i) := by
  classical
  let Z := fluxContributing S P V d k
  have hZ : Z.Finite := hsel.1.subset fun _ h => h.1
  let _ := hZ.fintype
  have hv (p : Z) : Measurable (fluxHitVector A T p) := by
    obtain ⟨hA,_,hc,ht⟩ := flux_turn_continuous hs hproper ho hd hk hsel p.property
    have he := (flux_turn_lipschitz hs hproper ho hd hk hsel p.property).2.2.1
    have hcont : ContinuousOn (fun θ => (fluxEndpoint A T (p,θ)).2) (Ioo (-π) π) := by
      have ht' : ContinuousOn (T p) (Ioo (-π) π) :=
        (hc.mono Ioo_subset_Icc_self).congr (fun _ h => (he (Ioo_subset_Ioc_self h)).symm)
      intro θ hθ
      have h := (ht θ (Ioo_subset_Icc_self hθ)).2.1
      rw [he (Ioo_subset_Ioc_self hθ)] at h
      exact (hA _ h θ).2.continuousAt.snd.comp_continuousWithinAt
        (f := fun t => (T p t,t)) ((ht'.prodMk continuousOn_id) θ hθ)
    convert hcont.measurable_piecewise (continuousOn_const (c := (0 : E3))) measurableSet_Ioo using 1
    funext θ
    by_cases h : θ ∈ Ioo (-π) π <;> simp [fluxHitVector,h]
  have hi := (ha.2 i.1).1 i.2
  unfold fluxHitJump
  refine Measurable.tsum fun j => ?_
  have hj := (ha.2 j.1).1 j.2
  have hm : MeasurableSet {r | FluxArcNext L g r i j} :=
    (measurableSet_lt measurable_const hi.2.2.1).inter
      ((measurableSet_lt measurable_const hj.2.2.1).inter (measurableSet_eq_fun
        (hi.2.2.2.comp (measurable_id.prodMk hi.2.2.1))
        (hj.2.2.2.comp (measurable_id.prodMk measurable_const))))
  exact (((hv i.1).comp (measurable_const.mul hi.2.1)).sub
    ((hv j.1).comp (measurable_const.mul hj.1))).norm.ennreal_ofReal.indicator
      (hm.inter (measurableSet_eq_fun hi.2.1 measurable_const).compl)

end RemovableSingularityLean.IntrinsicFlux
