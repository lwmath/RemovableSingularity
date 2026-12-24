/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxPeakGraph
public import RemovableSingularityLean.IntrinsicFlux.FluxPeakCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A projected disk of high curvature

§5. The projection of the high-curvature part contains
a disk. Its radius times the curvature threshold controls t times
the center curvature. The large-curvature case starts at two.
-/

public section

namespace RemovableSingularityLean.IntrinsicFlux

open Set Metric Filter Topology LocalGeometry RemovalCriteria OneSidedCurvature InnerProductSpace
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "D" => fderiv ℝ

local notation "U" => ball (0 : E3) 1
local notation "W" => Set.prod (closedBall (0 : E3) (1 / 2))
  (closedBall (0 : E3) 2 ⊓ Set.ofPred (fun z : E3 => 1 ≤ ‖z‖))

theorem flux_peak_projection {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ a : ℝ, 0 < a ∧
    ∀ {c : E3} {τ : ℝ}, ‖c‖ + |τ| / 2 ≤ 1 / 2 →
    ∀ {S : Set E3}, embedded_surface S → massStationary (fun y : E3 => F (c + τ • y)) S →
    ∀ {q n : E3} {t R : ℝ} {i : Plane →ₗᵢ[ℝ] E3} {u : Plane → ℝ},
    0 < R → R ≤ 1 → 0 < t → t < 1 / 4 → ‖n‖ = 1 →
    (∀ w, ⟪n,w⟫ = 0 ↔ ∃ z, i z = w) →
    u 0 = 0 → D u 0 = 0 →
    (∀ y ∈ ball 0 R, ContDiffAt ℝ 2 u y) →
    (∀ y ∈ ball 0 R, ‖D u y‖ ≤ 1) →
    (∀ y ∈ ball 0 R, ‖D (D u) y‖ ≤ 54) →
    (∀ y ∈ ball 0 R, ‖i y + u y • n‖ ≤ 1) →
    (∀ y ∈ ball 0 R, ‖q + t • (i y + u y • n)‖ ≤ 1 / 2) →
    (let g := fun y => q + t • (i y + u y • n)
     ∀ y ∈ ball 0 R, g y ∈ S ∧ g '' ball 0 R ∈ 𝓝[S] (g y)) →
    2 ≤ gapBaseCurvature S q →
    let X := fun y => q + t • (i y + u y • n)
    ∃ (Q : E3 → Plane) (x : Plane) (b r : ℝ), LipschitzWith 1 Q ∧ 0 < b ∧ 0 < r ∧
      a * R * (t * gapBaseCurvature S q) ≤ b*r ∧
      ball x r ⊆ Q '' {z ∈ X '' ball 0 R | b ≤ gapBaseCurvature S z} := by
  obtain ⟨a,ha,_,hpeak⟩ := flux_peak_graph hl hb hh hf hell
  refine ⟨a/432,by positivity,?_⟩
  intro c τ hτ S hs hstat q n t R i u hR hR' ht ht' hn hi hu hd hc hd' hH hg hp hS hq X
  obtain ⟨hcen,Q,hQ,hcmp⟩ := flux_peak_compare hs ht hR hn hi hu hd hc hd' hS
  have hbig : t ≤ ‖D (D u) 0‖ := by
    linarith only [hcen,mul_le_mul_of_nonneg_left hq ht.le]
  obtain ⟨x,r,hr,_,hsize,hdisk⟩ := hpeak hτ hs hstat hR hR' ht ht' hn hi hc hd' hH hg hp hS hbig
  let H := ‖D (D u) x‖
  have hpos : 0 < H := by
    have hh := (mul_pos hR (ht.trans_le hbig)).trans_le hsize
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hh (by norm_num)) hr.le
  refine ⟨Q,t • x,H / (54*t),t * (a*r),hQ,by positivity,by positivity,?_,?_⟩
  · have hbound : R * (t * gapBaseCurvature S q) ≤ 8 * (r * H) := by
      unfold H
      linarith only [mul_le_mul_of_nonneg_left hcen hR.le,hsize]
    calc
      _ = a/432 * (R * (t * gapBaseCurvature S q)) := by ring
      _ ≤ a/432 * (8 * (r * H)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by field_simp; ring
  intro z hz
  let y := t⁻¹ • z
  have he : t • y = z := smul_inv_smul₀ ht.ne' _
  have hy : y ∈ ball x (a*r) := by
    rw [mem_ball,dist_eq_norm]
    rw [mem_ball,dist_eq_norm,← he,← smul_sub,norm_smul_of_nonneg ht.le] at hz
    exact lt_of_mul_lt_mul_left hz ht.le
  obtain ⟨hy',hh⟩ := hdisk y hy
  obtain ⟨he',hb'⟩ := hcmp y hy'
  refine ⟨X y,⟨mem_image_of_mem X hy',?_⟩,he'.trans he⟩
  apply (div_le_iff₀ (by positivity : 0 < 54*t)).mpr
  change H / 2 ≤ ‖D (D u) y‖ at hh
  change ‖D (D u) y‖ ≤ 27 * (t * gapBaseCurvature S (X y)) at hb'
  linarith only [hh,hb']

end RemovableSingularityLean.IntrinsicFlux
