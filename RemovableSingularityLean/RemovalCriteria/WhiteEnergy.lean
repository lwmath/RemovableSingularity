/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature decay from the stationary graph estimate

§3. Use only a fixed oscillation bound for the scalar Hessian
on a smaller disk. The graph itself is constructed on the normalized
surface. The analytic estimate for the graph equation is an explicit
remaining input.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory LocalGeometry
open scoped RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure E3
variable {S : Set E3} {n : E3} {i : Plane →ₗᵢ[ℝ] E3}
    {u : Plane → ℝ} {a : Plane} {r b : ℝ} {W : Set E3}
local notation "G" => (fun x : Plane => i x + u x • n)
local notation "P" => i.toContinuousLinearMap.adjoint
local notation "H" => (fderiv ℝ (fderiv ℝ u))

/-- A fixed oscillation threshold for the scalar Hessian forces
geometric curvature at least 1/108 on the projected subdisk. -/
theorem white_energy_of_hessian (hs : embedded_surface S) (hn : ‖n‖ = 1)
    (hi : ∀ w, ⟪n, w⟫ = 0 ↔ ∃ z, i z = w)
    (hW : W ⊆ S) (hm : MeasurableSet W)
    (hint : IntegrableOn (fun x => gapBaseCurvature S x ^ 2) W μ)
    (hk : gapBaseCurvature S 0 = 1) (hr : 0 < r)
    (h0 : u 0 = 0) (hd : fderiv ℝ u 0 = 0)
    (hgraph : ∀ y ∈ ball 0 r, ContDiffAt ℝ 2 u y ∧ ‖fderiv ℝ u y‖ ≤ 2 ∧
      G y ∈ W ∧ P (G y) = y ∧ ∀ᶠ z in 𝓝 (G y), z ∈ S → G (P z) = z)
    (hbr : b ≤ r) (hosc : ∀ y ∈ ball 0 b, ‖H y - H 0‖ ≤ 1 / 4) :
    (1 / 108 : ℝ) ^ 2 * (surfaceMeasure Plane).real (ball 0 b) ≤
      ∫ x in W, gapBaseCurvature S x ^ 2 ∂μ := by
  have hh (y) (hy : y ∈ ball (0 : Plane) r) :
      ∀ᶠ z in 𝓝 y, G z ∈ S ∧ P (G z) = z :=
    (show ∀ᶠ z in 𝓝 y, z ∈ ball (0 : Plane) r from isOpen_ball.mem_nhds hy).mono fun z hz =>
      ⟨hW (hgraph z hz).2.2.1, (hgraph z hz).2.2.2.1⟩
  have hz : (0 : Plane) ∈ ball 0 r := mem_ball_self hr
  have hinv := (hgraph 0 hz).2.2.2.2
  rw [show G 0 = 0 by simp [h0]] at hinv
  obtain ⟨v, w, hv, hw, hlarge⟩ :=
    white_hessian_center hs hn hi (hgraph 0 hz).1 h0 hd (hh _ hz) hinv hk
  apply disk_area_le_curvature_integral_of_lower (by norm_num) hm hint (white_projection_lipschitz i)
  intro y hy
  have hyr : y ∈ ball (0 : Plane) r := ball_subset_ball hbr hy
  obtain ⟨hu, hdu, hyW, he, _⟩ := hgraph y hyr
  refine ⟨G y, ⟨hyW, ?_⟩, he⟩
  have hub := white_hessian_le_curvature hs hn hi hu hdu
    ((hh y hyr).mono fun _ h => h.1) hv hw
  have hdiff := ((H y - H 0) v).le_of_opNorm_le
    ((H y - H 0).le_of_opNorm_le (hosc y hy) v) w
  rw [hv, hw, mul_one, mul_one, Real.norm_eq_abs] at hdiff
  change |H y v w - H 0 v w| ≤ 1 / 4 at hdiff
  have hb' := abs_sub (H y v w) (H y v w - H 0 v w)
  rw [sub_sub_cancel] at hb'
  linarith only [hlarge, hdiff, hub, hb']

/-- White's first decay conclusion from the half-Hölder case of
the paper's interior graph estimate. Only the comparison with the
center is used. Both constants are chosen before the rescaling,
choice of tangent frame and graph. -/
theorem white_decay_of_graph_hessian {F : E3 → E3 → ℝ} {R ρ : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (ball (0 : E3) ρ \ {0}))
    (hρ : 0 < ρ) (hR : 0 < R) (hstat : stationary F S (ball (0 : E3) ρ \ {0}))
    (hi : IntegrableOn (fun x => gapBaseCurvature S x ^ 2) (S ∩ ball (0 : E3) R) μ)
    (hbound : ∀ c ∈ Ioc (0 : ℝ) 1,
      let s := min (c / 4) (1 / 16)
      ∃ δ C : ℝ, 0 < δ ∧ ∀ (p : E3) (ℓ : ℝ),
        let a := fun y : E3 => p + ℓ • y
        let T := a ⁻¹' S
        let V := a ⁻¹' (ball (0 : E3) ρ \ {0})
        let W := T ∩ closedBall (0 : E3) c
        p ∈ S → ‖p‖ < δ → 0 < ℓ → ℓ < δ →
        embedded_surface T → proper_in T V → stationary (fun y v => F (a y) v) T V →
        closedBall (0 : E3) c ⊆ V → (∀ x ∈ W, gapBaseCurvature T x ≤ 2) →
        ∀ (m : E3) (j : Plane →ₗᵢ[ℝ] E3) (v : Plane → ℝ),
          let Q := j.toContinuousLinearMap.adjoint
          let φ := fun y => j y + v y • m
          ‖m‖ = 1 → (∀ w, ⟪m, w⟫ = 0 ↔ ∃ z, j z = w) →
          v 0 = 0 → fderiv ℝ v 0 = 0 →
          (∀ y ∈ ball 0 s, ContDiffAt ℝ 2 v y ∧ ‖fderiv ℝ v y‖ ≤ 2 ∧
            φ y ∈ W ∧ Q (φ y) = y ∧ ∀ᶠ z in 𝓝 (φ y), z ∈ T → φ (Q z) = z) →
          ∀ y ∈ ball 0 (s / 2),
            ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) 0‖ ≤ C * Real.sqrt ‖y‖) :
    Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0) := by
  by_contra hn
  obtain ⟨c, hc, hc', hw⟩ := white_dilations_of_nondecay hs hp hρ hR hstat hi hn
  let s := min (c / 4) (1 / 16)
  have hs' : 0 < s := by unfold s; positivity
  obtain ⟨δ, C, hδ, hest⟩ := hbound c ⟨hc, hc'⟩
  have hcont : ContinuousAt (fun y : Plane => C * Real.sqrt ‖y‖) 0 := by fun_prop
  obtain ⟨d, hd, hsmall⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (gt_mem_nhds (show C * Real.sqrt ‖(0 : Plane)‖ < 1 / 4 by norm_num)))
  let t := min d (s / 2)
  have ht : 0 < t := lt_min hd (half_pos hs')
  let η := (1 / 108 : ℝ) ^ 2 * (surfaceMeasure Plane).real (ball 0 t)
  have hη : 0 < η := mul_pos (by norm_num) (white_disk_area_pos ht)
  obtain ⟨p, ℓ, hps, hpδ, hℓ, hℓδ, hT, hTV, hstat', hsub, hcW, ho, hk, hk', hiW, hlt⟩ :=
    hw (min δ η) (lt_min hδ hη)
  obtain ⟨m, j, v, hm, hj, hz, hdv, hg⟩ := white_scalar_disk hT ho hc hcW hk'
  have he := hest p ℓ hps (lt_min_iff.mp hpδ).1 hℓ (lt_min_iff.mp hℓδ).1
    hT hTV hstat' hsub hk' m j v hm hj hz hdv hg
  apply (lt_min_iff.mp hlt).2.not_ge
  refine white_energy_of_hessian hT hm hj inter_subset_left hcW.measurableSet hiW hk hs'
    hz hdv hg ((min_le_right d _).trans (half_le_self hs'.le)) ?_
  intro y hy
  have hlt' : C * Real.sqrt ‖y‖ < 1 / 4 := hsmall (ball_subset_ball (min_le_left _ _) hy)
  exact (he y (ball_subset_ball (min_le_right _ _) hy)).trans hlt'.le

end RemovableSingularityLean.RemovalCriteria
