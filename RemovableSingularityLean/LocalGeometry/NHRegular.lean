/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.NHChoose
public import RemovableSingularityLean.LocalGeometry.NHGap
public import RemovableSingularityLean.LocalGeometry.NHField
import RemovableSingularityLean.LocalGeometry.NHEstimate
import RemovableSingularityLean.LocalGeometry.NHShiftMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform signed height in a fixed graph frame

§2. The scale is the absolute value of the
actual central intersection. Both choices of the base sheet are
allowed. The horizontal displacement is small in Lipschitz norm.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Ω" => ball (0 : E3) 1
local notation "D" => fderiv ℝ

/-- Quantitative estimates used by the second derivative calculation. -/
@[expose] def nhControl (u v t : E → ℝ) (r R p γ C b : ℝ) : Prop :=
  let V := ball (0 : E) r
  let g := fun x => t x • graphNormalHorizontal (D u x)
  nhCross u v t r R ∧
  dtNormBound (v-u) r p γ (C*b) ∧
  nhBound V γ (C*b) t ∧ nhBound V γ (C*b) (D t) ∧
  (∀ x ∈ V, b ≤ C*|t x|) ∧
  (∀ x ∈ V, ‖g x‖ ≤ C*b) ∧
  (∀ x ∈ V, ∀ y ∈ V, ‖g x - g y‖ ≤ C*b*dist x y) ∧
  ∀ τ ∈ Icc (0 : ℝ) 1, LipschitzOnWith 2 (fun x => x + τ • g x) V ∧
    AntilipschitzWith 2 (fun x : V => (x : E) + τ • g x)

theorem nh_regular {l L r R p γ : ℝ} (hl : 0 < l) (hL : 0 < L)
    (hr : 0 < r) (hrR : r < R) (hR : R < 1)
    (hp : 1 < p) (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ C*δ ≤ 1/2 ∧
    ∀ (F : E3 → E3 → ℝ),
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ x ∈ Ω, ∀ n : E3, ‖n‖ = 1 →
        ‖D (Function.uncurry F) (x, n)‖ ≤ L ∧
        ‖D (D (Function.uncurry F)) (x, n)‖ ≤ L ∧
        ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (x, n)‖ ≤ L) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
    ∀ (q n : E3) (t : ℝ) (i : E →ₗᵢ[ℝ] E3) (u v : E → ℝ),
      0 < t → t ≤ 1 → ‖n‖ = 1 → (∀ w, ⟪n, i w⟫ = 0) →
      dt_solution F q n t i (1/4) u → dt_solution F q n t i (1/4) v →
      ((∀ y ∈ ball 0 1, u y < v y) ∨ ∀ y ∈ ball 0 1, v y < u y) →
      ∀ s : ℝ, 0 + s • graphNormalHorizontal (D u 0) ∈ ball (0 : E) 1 →
      u 0 + s * graphNormalVertical (D u 0) = v (0 + s • graphNormalHorizontal (D u 0)) →
      |s| ≤ δ → 0 < |s| ∧ ∃ t : E → ℝ, t 0 = s ∧ nhControl u v t r R p γ C |s| := by
  obtain ⟨B,hB,hgap⟩ := nh_gap hl hL hr (hrR.trans hR) hp hγ hγ'
  obtain ⟨d,hd,hd',hchoose⟩ := nh_choose hr hrR hR hB
  obtain ⟨H,hH,hfield⟩ := nh_field hl hL (hr.trans hrR) hR hγ hγ'
  obtain ⟨J,hJ,hest⟩ := nh_estimate hH (by positivity : 0 < 4*B) hrR.le hR.le hγ hγ'
  let C := max J (4*B)
  have hc : 0 < C := hJ.trans_le (le_max_left ..)
  let δ := min d (1/2/C)
  have hδ : 0 < δ := lt_min hd (by positivity)
  have hδd : δ ≤ d := min_le_left ..
  have hsmall : C*δ ≤ 1/2 := by rw [mul_comm]; exact (le_div_iff₀ hc).mp (min_le_right ..)
  refine ⟨C,δ,hc,hδ,hδd.trans hd',hsmall,?_⟩
  intro F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho s hz he hs
  have hb := nh_vertical_gap hv.1 hv.2.1 (mem_ball_self one_pos) hz he
  have h₀ : 0 < |s| := by
    have hne : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (ho.elim
      (fun h => (h 0 (mem_ball_self one_pos)).ne') (fun h => (h 0 (mem_ball_self one_pos)).ne))
    linarith only [hb,abs_pos.mpr hne]
  obtain ⟨hw,hrev⟩ := hgap F hh hf hU hell q n T i u v ht ht' hn hi hu hv ho
  obtain ⟨t,ht₀,hcross,hsize⟩ := hchoose hu.1 hv.1 hu.2.1 hv.2.1 hz he (hs.trans hδd)
    (fun x hx => ⟨(hw.1 x hx).1,hrev x hx⟩)
  have hw' : dtNormBound (v-u) r p γ (4*B*|s|) := dt_norm_mono hw
    ((mul_le_mul_of_nonneg_left hb hB.le).trans (by linarith only [mul_pos hB h₀]))
  have hsub : ball (0 : E) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have hu' : ball (0 : E) R ⊆ ball 0 1 := ball_subset_ball hR.le
  obtain ⟨hdn,hN,ha,hDN,hDa,_⟩ := hfield F hh hf hU hell q n T i u ht ht' hn hi hu
  have hhv := (hfield F hh hf hU hell q n T i v ht ht' hn hi hv).2.2.2.2.2
  have restrict {X : Type} [NormedAddCommGroup X] {f : E → X}
      (h : nhBound (ball 0 R) γ H f) : nhBound (ball 0 r) γ H f :=
    ⟨fun x hx => h.1 x (hsub hx), fun x hx y hy => h.2 x (hsub hx) y (hsub hy)⟩
  obtain ⟨h₁,h₂,hg,hgl⟩ := hest (u := u) (v := v) (t := t) h₀ (hs.trans (hδd.trans hd'))
    (fun x hx => hu.1 x (hu' (hsub hx))) (fun x hx => hv.1 x (hu' hx))
    (fun x hx => (hv.2.1 x (hu' hx)).trans (by norm_num)) hhv (fun x hx => hdn x (hsub hx))
    (restrict hN) (restrict ha) (restrict hDN) (restrict hDa)
    ⟨fun x hx => (hw'.1 x hx).2,hw'.2.1⟩ (fun x hx =>
      ⟨(hcross x hx).1,(nh_normal_bounds _).1,(hsize x hx).1,(hcross x hx).2.1,
        (hcross x hx).2.2.1,(hcross x hx).2.2.2.1⟩)
  have hj : J*|s| ≤ C*|s| := mul_le_mul_of_nonneg_right (le_max_left ..) h₀.le
  have hbc : 4*B ≤ C := le_max_right ..
  have hsm := hj.trans ((mul_le_mul_of_nonneg_left hs hc.le).trans hsmall)
  exact ⟨h₀,t,ht₀,hcross,dt_norm_mono hw' (mul_le_mul_of_nonneg_right hbc h₀.le),
    nh_mono h₁ hj,nh_mono h₂ hj,fun x hx =>
      (hsize x hx).2.trans (mul_le_mul_of_nonneg_right hbc (abs_nonneg _)),
    fun x hx => (hg x hx).trans hj,fun x hx y hy =>
      (hgl x hx y hy).trans (mul_le_mul_of_nonneg_right hj dist_nonneg),
    fun _ hτ => nh_shift_bilip hsm hgl hτ⟩

end RemovableSingularityLean.LocalGeometry
