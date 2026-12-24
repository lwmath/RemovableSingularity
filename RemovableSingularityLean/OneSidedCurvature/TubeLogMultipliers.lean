/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeLogLocal
import RemovableSingularityLean.OneSidedCurvature.TubeLogMultiplier
public import RemovableSingularityLean.OneSidedCurvature.TubeTiltDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform estimates for the three component multipliers

§4. For each fixed unit direction the leading derivative
is linear in the tangential derivative of the tilt vector. The error
is bounded by the inverse of the regularized length.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology Metric MeasureTheory LocalGeometry RemovalCriteria InnerProductSpace
open scoped RealInnerProductSpace ContDiff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "D" => fderiv ℝ
local notation "Jet" => ℝ × E3
local notation "μ" => surfaceMeasure E3
local notation "Disk" => ball (0 : Plane)
local notation "Cl" => closedBall (0 : Plane)
local notation "B" => ball (0 : E3) 1
variable {M S U W : Set E3} {N : E3 → E3} {F : E3 → E3 → ℝ}

theorem tube_log_multipliers {L l : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    {J₀ : ℝ} (hJ₀ : 0 < J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ B, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ B, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y,z)) →
      (∀ y ∈ B, ∀ n : E3, ‖n‖ = 1 → ∀ u, ⟪n,u⟫ = 0 →
        l * ‖u‖ ^ 2 ≤ joP F (y,n) u u) →
      tubeChordBounds F J₀ →
    ∀ {S U : Set E3} {e x : E3} {w : E3 → ℝ} {g : E3 → ℝ} {τ : ℝ},
      let h := graphHeight e w
      let f := tubeTilt S e w x
      let N := leafNormal h
      let H := fun y => h y + τ
      IsOpen U → U ⊆ closedBall 0 (1 / 2) → ‖e‖ = 1 →
      (∀ y ∈ U, ContDiffAt ℝ 2 w (y - ⟪e,y⟫ • e)) →
      (∀ y ∈ U, ‖D w (y - ⟪e,y⟫ • e)‖ ≤ 1) →
      (∀ y ∈ U, ‖D (D w) (y - ⟪e,y⟫ • e)‖ ≤ L) →
      embedded_surface S → S ⊆ U → x ∈ S → defines_surface_at 2 g S x → 0 < H x →
      let A := tubeMetric F x (N x)
      let v := fun y => svProj (N y) (leafNormal g y)
      let G := (svProj (leafNormal g x)).comp (ContinuousLinearMap.adjoint (D v x))
      let b := fun t => tubeLogComponent F e t w (leafNormal g)
      let s := tubeLogSquare F e w (leafNormal g) τ
      let d := tubeDefect S N (tubeReference e w) x
      let u := f + H x
      u ^ 2 ≤ C * s x ∧ ‖G‖ ≤ C * (d + u) ∧
        ∀ t, ‖t‖ = 1 →
          let W := gapBaseGradient S (fun y => b t y / s y) x
          let Y := G (A (v x))
          |b t x| ≤ C * u ∧
          ‖W - ((s x)⁻¹ • G (A t) - (2 * b t x / s x ^ 2) • Y)‖ ≤ C * u / s x ∧
          ‖W‖ ≤ C * (d + u) / s x := by
  obtain ⟨J,hJ,hlocal⟩ := tube_log_local_uniform hl hL hJ₀
  obtain ⟨R,hR,hmtr⟩ := tube_metric hJ₀
  let K := J + R + (1 + 6 * L) + 2 * (1 / l + 1)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨C,hC,hbound⟩ := tube_log_multiplier hk
  refine ⟨K + C,by positivity,?_⟩
  intro F hh hf hell hchord
    S U e x w g τ h f N H ho hu he hw hd hm hs hsu hx hg hp A v G b s d u
  obtain ⟨hpos,hlo,_,hv,hA,hH,herr,hb⟩ := hlocal hh hf hell hchord ho hu he hw hd hm hs hsu hx hg hp
  obtain ⟨hrep,_,_,hjet'⟩ := tube_angular_gradient hs hx hg he ((ho.eventually_mem (hsu hx)).mono hw)
  have hjet (t) : gapBaseGradient S (fun y => ⟪t,v y⟫) x = G t := hjet' t
  have heq : f = ‖v x‖ := hrep.self_of_nhdsWithin hx
  have hf₀ : 0 ≤ f := heq.symm ▸ norm_nonneg _
  have hd₀ : 0 ≤ d := by
    simp only [d,tubeDefect,tubeChoice,tubeDistance]
    split_ifs <;> positivity
  have hfu : f ≤ u := le_add_of_nonneg_right hp.le
  have hu₀ := hf₀.trans hfu
  have hj : J ≤ K := by unfold K; have := one_div_pos.mpr hl; linarith
  have hku : u ^ 2 ≤ K * s x := by
    have hc : 2 * (1 / l + 1) ≤ K := by unfold K; linarith
    have hh₁ : f ^ 2 ≤ 1 / l * s x := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀' hl]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans hlo
    have hh₂ : H x ^ 2 ≤ s x := (le_add_of_nonneg_left (by positivity : 0 ≤ l * f ^ 2)).trans hlo
    unfold u
    linarith only [hh₁,hh₂,sq_nonneg (f - H x),mul_le_mul_of_nonneg_right hc hpos.le]
  have hG : ‖G‖ ≤ K * (d + u) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro t ht
    rw [← hjet]
    refine (tube_tilt_derivative hs hx hg ho he hw hd hm (hsu hx) ht).trans ?_
    have h₁ : 1 + 6 * L ≤ K := by unfold K; have := one_div_pos.mpr hl; linarith
    change d + 6 * L * f ≤ _
    linarith only [hu₀,mul_le_mul_of_nonneg_left hfu hL,mul_nonneg hL hd₀,
      mul_le_mul_of_nonneg_right h₁ (add_nonneg hd₀ hu₀)]
  have hn : ‖N x‖ = 1 := NormedSpace.norm_normalize
    (norm_pos_iff.mp (zero_lt_one.trans_le (tube_height_jet he hw hd hm (hsu hx)).2.1.1))
  have hr : R ≤ K := by unfold K; have := one_div_pos.mpr hl; linarith
  have ha : ‖A‖ ≤ K := (hmtr hh hf hchord (hu (hsu hx)) hn hn
    (by rw [real_inner_self_eq_norm_sq]; positivity)).2.2.1.trans hr
  have hGA (t : E3) : ‖G (A t)‖ ≤ K ^ 2 * (d + u) * ‖t‖ := by
    refine (G.le_of_opNorm_le hG _).trans ((mul_le_mul_of_nonneg_left (A.le_of_opNorm_le ha _)
      (by positivity : 0 ≤ K * (d + u))).trans_eq ?_)
    ring
  have hkc : K ≤ K + C := le_add_of_nonneg_right hC.le
  refine ⟨hku.trans (mul_le_mul_of_nonneg_right hkc hpos.le),
    hG.trans (mul_le_mul_of_nonneg_right hkc (by positivity)),?_⟩
  intro t ht W Y
  obtain ⟨hb₁,hb₂⟩ := hb t ht
  have hb₃ := mul_le_mul hj hfu hf₀ hk.le
  have hy : ‖Y‖ ≤ K ^ 2 * (d + u) * u :=
    (hGA _).trans (mul_le_mul_of_nonneg_left (heq.symm.trans_le hfu) (by positivity))
  have hz : ‖G (A t)‖ ≤ K ^ 2 * (d + u) := by simpa only [ht,mul_one] using hGA t
  have hquot := (tube_log_jet (F := F) (e := e) (g := g) (w := w) (τ := τ) hs hx 0 0
    hpos hp hv (hA.differentiableAt one_ne_zero) hH).2.2.2 t
  obtain ⟨h₁,h₂⟩ := hbound hpos hu₀ (le_add_of_nonneg_left hd₀) hku (hb₁.trans hb₃)
    hy (herr.trans (mul_le_mul_of_nonneg_right hj (sq_nonneg u))) hz (hb₂.trans hb₃) hquot.2
  have hck : C ≤ K + C := le_add_of_nonneg_left hk.le
  exact ⟨(hb₁.trans hb₃).trans (mul_le_mul_of_nonneg_right hkc hu₀),
    h₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hck hu₀) hpos.le),
    h₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hck
      (add_nonneg hd₀ hu₀)) hpos.le)⟩

end RemovableSingularityLean.OneSidedCurvature
