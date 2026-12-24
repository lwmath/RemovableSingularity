/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnHolder
public import RemovableSingularityLean.StableRemoval.FullTurnGap
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the endpoint normal difference

§7. Compare first along the terminal tangent graph,
then across the signed normal displacement on the initial sheet.
The scale l is the radius parameter of the open domain, half of
the threshold used to select the good points.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff

local notation "E" => ENNReal.ofReal
local notation "U" => ball (0 : E3) 1

theorem full_turn_endpoint {F : E3 → E3 → ℝ} {L : ℝ} (hL : 0 < L)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → L ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      L * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Set E3} {Y N : E3 → E3} {a : E3 → ℝ} {x : E3} {l b Δ : ℝ},
      embedded_surface S → proper_in S (U \ {0}) → stationary F S (U \ {0}) →
      ContinuousOn N S → (∀ z ∈ S, euclideanUnitNormal S z (N z)) →
      0 < l → b ∈ Ioc (0:ℝ) (1/65536) → Continuous Y → FullTurnSheet S Y N l b a →
      x ∈ fullTurnDomain S Y N l b → ‖x‖ < 1/4 → 0 ≤ Δ → dist x (Y x) ≤ 6*‖x‖*Δ →
      let w := fun p => a p • N p
      let Z := gapLogGradient (fullTurnDomain S Y N l b) w
      let K := ‖Y x‖ * gapBaseCurvature S (Y x)
      let H := 2*C*(96/l)*Real.sqrt (96/l)
      ‖w x‖ ≤ 54*‖x‖*Δ ∧ intrinsicEDist S (Y x) (x + w x) ≤ E (48*‖x‖*Δ) ∧
        ‖N (Y x) - N x‖ ≤ 96*Δ*K + H*Δ*Real.sqrt Δ + 216*Δ*(‖x‖*‖Z x‖) := by
  obtain ⟨C,hC,hmod⟩ := full_turn_terminal_modulus hL hb hh hf hell
  refine ⟨C,hC,?_⟩
  intro S Y N a x l b Δ hs hp hstat hc hn hl hb' hY ha hx hr hΔ hdist w Z K H
  let y := Y x
  let q := x + w x
  let t := l*‖y‖/2
  let d := 8*dist x y
  obtain ⟨hy,he,hr',_,hdy,hd,hN⟩ := full_turn_domain_end hx
  obtain ⟨hq,hD,ha',hN',_⟩ := ha x hx
  have hw : ‖w x‖ ≤ 54*‖x‖*Δ := by
    rw [show w x = a x • N x from rfl,norm_smul,(hn x hx.1).1,mul_one,Real.norm_eq_abs]
    linarith only [ha',hdist]
  have hD' : d ≤ 48*‖x‖*Δ := by unfold d y; linarith only [hdist]
  refine ⟨hw,hD.trans (ENNReal.ofReal_le_ofReal hD'),?_⟩
  have hr₀ : 0 < ‖y‖ := norm_pos_iff.mpr (hp.1 hy).2
  have hscale := (le_div_iff₀ hr₀).mp hdy
  have ht : 0 < t := half_pos (mul_pos hl hr₀)
  have ht' : t < 1/4 := by
    have hu := hscale.trans (cappedRadius_le_cap (by positivity : 0 ≤ ‖y‖/100) S y)
    change ‖y‖ ≤ 1/4 at hr'
    unfold t
    linarith only [hu,hr']
  have hd' : d < t/512 := by
    unfold d t y
    linarith only [hd,mul_le_mul_of_nonneg_right hb'.2 (mul_pos hl hr₀).le,mul_pos hl hr₀]
  have hcurv (z) (hz : z ∈ S) (h : intrinsicEDist S y z < E t) :
      t * gapBaseCurvature S z ≤ 1 := by
    have hr := cappedRadius_pos hs (by positivity : 0 < ‖y‖/100) hy
    have ht₀ : t ≤ cappedRadius S (‖y‖/100) y / 2 :=
      div_le_div_of_nonneg_right hscale zero_le_two
    have hκ := gapBaseCurvature_le_of_intrinsicEDist_le_half hs
      (by positivity : 0 < ‖y‖/100) hy hz (h.le.trans (ENNReal.ofReal_le_ofReal ht₀))
    linarith only [(le_div_iff₀ hr).mp hκ,mul_le_mul_of_nonneg_right ht₀
      (gapBaseCurvature_nonneg S z)]
  have hclose : ‖N y - N q‖ ≤ 1 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (N x) _).trans ?_
    rw [norm_sub_rev (N y)]
    unfold y q w
    linarith only [hN,hN',hb'.2]
  obtain ⟨hk,hks⟩ := full_turn_terminal_ball hp hy hr' hdy
  have hterm : ‖N y-N q‖ ≤ 2*(d * gapBaseCurvature S y + C*(d/t)*Real.sqrt (d/t)) :=
    hmod hs hstat hc hn hy hq (he.trans_lt hr) ht ht' hk (hks.trans inter_subset_left)
      (fun z hz h => ⟨subset_closure ⟨hz,h⟩,hcurv z hz h⟩) (by unfold d; positivity) hd' hD hclose
  have hlim : d/t ≤ (96/l)*Δ := by
    rw [div_le_iff₀ ht]
    unfold t y
    rw [he,show (96/l)*Δ*(l*‖x‖/2) = 48*‖x‖*Δ by
      rw [mul_right_comm,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hl.ne']
      ring]
    exact hD'
  have hu := mul_le_mul hlim (Real.sqrt_le_sqrt hlim) (Real.sqrt_nonneg _) (by positivity)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 96/l)] at hu
  have hk' : d * gapBaseCurvature S y ≤ 48*Δ*K := by
    have h₁ := mul_le_mul_of_nonneg_right hD' (gapBaseCurvature_nonneg S y)
    unfold K
    rw [he]
    change d * gapBaseCurvature S y ≤ 48*Δ*(‖x‖ * gapBaseCurvature S y)
    linarith only [h₁]
  have hlog : ‖N x - N q‖ ≤ 4 * (‖w x‖ * ‖Z x‖) :=
    (full_turn_height hs hp hc hn hl hb' hY ha hx).2.2.2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (N q) _).trans ?_
  rw [norm_sub_rev (N q)]
  change ‖N y - N q‖ + _ ≤ _
  unfold H
  linarith only [hterm,hk',mul_le_mul_of_nonneg_left hu hC,hlog,
    mul_le_mul_of_nonneg_right hw (norm_nonneg (Z x))]

end RemovableSingularityLean.StableRemoval
