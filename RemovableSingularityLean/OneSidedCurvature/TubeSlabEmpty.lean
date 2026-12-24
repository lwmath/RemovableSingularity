/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeSlabBound
public import RemovableSingularityLean.OneSidedCurvature.TubeBallCount
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excluding large tilt in a thin slab

§4. A single large-tilt point forces at least one center in
the intrinsic covering. The slab energy on the first thickening of
the compact set bounds the number of centers strictly below one.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "μ" => surfaceMeasure E3
local notation "B" => ball (0 : E3) 1

theorem tube_slab_empty {L l Λ : ℝ} (hΛ : 0 < Λ) (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ C c : ℝ, 0 < C ∧ c ∈ Ioc (0 : ℝ) (1 / 8) ∧
      ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n ∧ F y n ≤ Λ) →
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
      ∀ {S U : Set E3} {e : E3} {w : E3 → ℝ} {K : Set E3} {t ε : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ z ∈ U, ContDiffAt ℝ 2 w (z - ⟪e,z⟫ • e)) →
      (∀ z ∈ U, ‖fderiv ℝ w (z - ⟪e,z⟫ • e)‖ ≤ 1) →
      (∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ w) (z - ⟪e,z⟫ • e)‖ ≤ L) →
      stationary F {y ∈ U | h y = 0} U → embedded_surface S → proper_in S U →
      stationary F S U → stable F S U →
      (∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
        ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧
          ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y)) →
      (∀ y ∈ S, y + (-h y) • e ∈ U) → 0 ≤ ε → (∀ x ∈ S, |h x| ≤ ε) →
      IsCompact K → t ∈ Ioc (0 : ℝ) c → ε ≤ t →
      cthickening (3 * t) K ⊆ U → cthickening t K ⊆ ball 0 (1 / 4) →
      E (C * ε ^ 2 / t ^ 4) * μ S < 1 → ∀ x ∈ S ∩ K, f x < δ := by
  obtain ⟨a,ha,hcount⟩ := tube_ball_count_uniform hl hL hJ₀ hδ
  obtain ⟨b,hb₀,henergy⟩ := tube_slab_bound hΛ hl hL hJ₀
  let c := (1 / 8 : ℝ) / (L + 1)
  have hc : c ∈ Ioc (0 : ℝ) (1 / 8) :=
    ⟨by unfold c; positivity,div_le_self (by norm_num) (le_add_of_nonneg_left hL)⟩
  refine ⟨b / a,c,by positivity,hc,?_⟩
  intro F hb hh hf hell hjoint
    S U e w K t ε h f ho hu he hw hd hm href hs hp hstat hstable hor hfoot hε hheight
    hk ht hεt hth hball hsmall x hx
  have hb' (x) (hx : x ∈ B) n hn := (hb x hx n hn).1
  have ht' := ht.1
  have ht₁ := ht.2.trans hc.2
  have hscale : 6 * L ^ 2 * t ^ 2 ≤ 1 / 8 := by
    have hlt : L * t ≤ 1 / 8 := by
      have h := (le_div_iff₀' (by positivity : 0 < L + 1)).mp ht.2
      linarith only [h,ht']
    linarith only [pow_le_pow_left₀ (mul_nonneg hL ht'.le) hlt 2]
  let V := cthickening t K
  have hv : V ⊆ U := (cthickening_mono (by linarith only [ht'] : t ≤ 3 * t) K).trans hth
  have ht₂ : cthickening (2 * t) V ⊆ U := by
    refine (cthickening_cthickening_subset (by positivity) ht'.le K).trans ?_
    rwa [show 2 * t + t = 3 * t by ring]
  obtain ⟨Z,hz,_,hcov,hy⟩ := hcount hb' hh hf hell hjoint (τ := 0) (η := 1 / 10) ho he hw hd hm hs hp hstat
    ⟨ht',ht₁⟩ hscale (by norm_num) hk.closure (Subset.refl V) hv hball
  have hbd := henergy hb hh hf hell hjoint ho hu he hw hd hm href hs hp hstat hstable hor hfoot hε hheight
    hk.cthickening ⟨ht',by linarith only [ht₁]⟩ ht₂ (1 / 10) (by norm_num)
  by_contra! hlarge
  have hlow : h x + 0 < 2 * t := by
    linarith only [(le_abs_self _).trans (hheight x hx.1),hεt,ht']
  obtain ⟨z,hz',_⟩ := hcov x ⟨hx,hlow,hlarge⟩
  have hcard : (1 : ℝ≥0∞) ≤ Nat.card Z := by
    let := hz.fintype
    let : Nonempty Z := ⟨⟨z,hz'⟩⟩
    exact_mod_cast (show 1 ≤ Nat.card Z from Nat.card_pos)
  have hcost : E a ≤ E (b * ε ^ 2 / t ^ 4) * μ S :=
    (le_mul_of_one_le_left bot_le hcard).trans (hy.trans hbd)
  apply hsmall.not_ge
  refine le_trans ?_ ((mul_le_mul_right hcost (E (1 / a))).trans_eq ?_)
  · rw [← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ ha.ne',ENNReal.ofReal_one]
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end RemovableSingularityLean.OneSidedCurvature
