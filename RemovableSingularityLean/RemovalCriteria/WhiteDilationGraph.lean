/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Curvature integral on a projected disk

§3. Use the orthogonal projection to lower-bound area. On a
fixed disk, a common modulus of curvature at its center yields a
positive integral bound independent of the surface and graph.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set MeasureTheory LocalGeometry
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => (surfaceMeasure E3)

variable {T W : Set E3} {r : ℝ} {Q : E3 → Plane}

/-- Area of the projected high-curvature part controls its curvature
integral, without any multiplicity bound on the projection. -/
theorem disk_area_le_curvature_integral_of_lower {b : ℝ} (hb : 0 < b)
    (hm : MeasurableSet W)
    (hi : IntegrableOn (fun z => gapBaseCurvature T z ^ 2) W μ)
    (hQ : LipschitzWith 1 Q)
    (hproj : ball 0 r ⊆ Q '' {x ∈ W | b ≤ gapBaseCurvature T x}) :
    b ^ 2 * (surfaceMeasure Plane).real (ball 0 r) ≤
      ∫ x in W, gapBaseCurvature T x ^ 2 ∂μ := by
  let k := fun z => gapBaseCurvature T z ^ 2
  let H := {x | b ^ 2 ≤ k x}
  have hsub : ball 0 r ⊆ Q '' (H ∩ W) := by
    intro z hz
    obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := hproj hz
    exact ⟨x, ⟨pow_le_pow_left₀ hb.le hx' 2, hx⟩, rfl⟩
  have ha : surfaceMeasure Plane (ball 0 r) ≤ (surfaceMeasure E3).restrict W H := by
    rw [Measure.restrict_apply' hm, surfaceMeasure, surfaceMeasure, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_right ((measure_mono hsub).trans ?_) _
    simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
      hQ.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (H ∩ W)
  have hi' : Integrable k ((surfaceMeasure E3).restrict W) := hi
  have hf : (surfaceMeasure E3).restrict W H < ∞ :=
    hi'.measure_ge_lt_top (pow_pos hb 2)
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf.ne ha)
    (sq_nonneg b)) ?_
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi' _

theorem disk_area_le_curvature_integral (hm : MeasurableSet W)
    (hi : IntegrableOn (fun z => gapBaseCurvature T z ^ 2) W μ)
    (hQ : LipschitzWith 1 Q)
    (hproj : ball 0 r ⊆ Q '' {x ∈ W | 1 / 2 ≤ gapBaseCurvature T x}) :
    1 / 4 * (surfaceMeasure Plane).real (ball 0 r) ≤
      ∫ x in W, gapBaseCurvature T x ^ 2 ∂μ := by
  have he := disk_area_le_curvature_integral_of_lower (b := 1 / 2) (by norm_num) hm hi hQ hproj
  norm_num at he ⊢
  exact he

theorem white_disk_area_pos (hr : 0 < r) :
    0 < (surfaceMeasure Plane).real (ball 0 r) := by
  let _ : (μH[2] : Measure Plane).IsAddHaarMeasure := by
    simpa using (isAddHaarMeasure_hausdorffMeasure («E» := Plane))
  rw [measureReal_def, surfaceMeasure, smul_apply, smul_eq_mul]
  have hp := measure_ball_pos (μH[2] : Measure Plane) 0 hr
  have hf : (μH[2] : Measure Plane) (ball 0 r) < ∞ := measure_ball_lt_top
  exact ENNReal.toReal_pos (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) hp.ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne)

/-- A fixed graph disk and a uniform modulus of the curvature at its
center suffice for a fixed positive lower bound. -/
theorem white_graph_curvature_integral {ω : Plane → ℝ} (hr : 0 < r)
    (hω : Tendsto ω (𝓝 0) (𝓝 0)) :
    ∃ η : ℝ, 0 < η ∧ ∀ (T W : Set E3), MeasurableSet W →
      IntegrableOn (fun z => gapBaseCurvature T z ^ 2) W μ →
      gapBaseCurvature T 0 = 1 →
      ∀ (Q : E3 → Plane) (φ : Plane → E3), LipschitzWith 1 Q → φ 0 = 0 →
      (∀ a ∈ ball 0 r, φ a ∈ W ∧ Q (φ a) = a ∧
        |gapBaseCurvature T (φ a) - gapBaseCurvature T (φ 0)| ≤ ω a) →
      η ≤ ∫ x in W, gapBaseCurvature T x ^ 2 ∂μ := by
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : Plane) hr)
      (hω.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  refine ⟨1 / 4 * (surfaceMeasure Plane).real (ball 0 b),
    mul_pos (by norm_num) (white_disk_area_pos hb), ?_⟩
  intro T W hm hi hk P φ hP hφ hgraph
  refine disk_area_le_curvature_integral hm hi hP ?_
  intro a ha
  obtain ⟨ha', haω⟩ := hball ha
  have hlt : ω a < 1 / 2 := haω
  obtain ⟨hW, he, hc⟩ := hgraph a ha'
  refine ⟨φ a, ⟨hW, ?_⟩, he⟩
  rw [hφ, hk, abs_le] at hc
  linarith

/-- Conditional first step of White's criterion. The outstanding input
is a graph disk and a common modulus at the center for the indicated
family of rescalings. It involves no integral lower bound. -/
theorem white_decay_of_uniform_graphs {S : Set E3} {G : E3 → E3 → ℝ} {R ρ : ℝ}
    (hs : embedded_surface S) (hp : proper_in S (ball (0 : E3) ρ \ {0}))
    (hρ : 0 < ρ) (hR : 0 < R) (hstat : stationary G S (ball (0 : E3) ρ \ {0}))
    (hi : IntegrableOn (fun x => gapBaseCurvature S x ^ 2) (S ∩ ball (0 : E3) R) μ)
    (hgraph : ∀ c ∈ Ioc (0 : ℝ) 1, ∃ (δ r : ℝ) (ω : Plane → ℝ),
      0 < δ ∧ 0 < r ∧ Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ (p : E3) (ℓ : ℝ),
        let a := fun y : E3 => p + ℓ • y
        let T := a ⁻¹' S
        let V := a ⁻¹' (ball (0 : E3) ρ \ {0})
        let W := T ∩ closedBall (0 : E3) c
        p ∈ S → ‖p‖ < δ → 0 < ℓ → ℓ < δ →
        embedded_surface T → proper_in T V → stationary (fun y v => G (a y) v) T V →
        closedBall (0 : E3) c ⊆ V → IsCompact W →
        (0 : E3) ∈ T → gapBaseCurvature T 0 = 1 →
        (∀ y ∈ W, gapBaseCurvature T y ≤ 2) →
        ∃ (Q : E3 → Plane) (φ : Plane → E3), LipschitzWith 1 Q ∧ φ 0 = 0 ∧
          ∀ a ∈ ball 0 r, φ a ∈ W ∧ Q (φ a) = a ∧
            |gapBaseCurvature T (φ a) - gapBaseCurvature T (φ 0)| ≤ ω a) :
    Tendsto (fun x => ‖x‖ * gapBaseCurvature S x) (𝓝[S] 0) (𝓝 0) := by
  by_contra hn
  obtain ⟨c, hc, hc', hw⟩ := white_dilations_of_nondecay hs hp hρ hR hstat hi hn
  obtain ⟨δ, b, ω, hδ, hb, hω, hg⟩ := hgraph c ⟨hc, hc'⟩
  obtain ⟨η, hη, hlow⟩ := white_graph_curvature_integral hb hω
  obtain ⟨p, ℓ, hps, hpδ, hℓ, hℓδ, hT, hTV, hstat', hsub, hcW, ho, hk, hk', hiW, hlt⟩ :=
    hw (min δ η) (lt_min hδ hη)
  obtain ⟨P, φ, hP, hφ, hmod⟩ := hg p ℓ hps (lt_min_iff.mp hpδ).1 hℓ
    (lt_min_iff.mp hℓδ).1 hT hTV hstat' hsub hcW ho hk hk'
  exact (lt_min_iff.mp hlt).2.not_ge (hlow _ _ hcW.measurableSet hiW hk P φ hP hφ hmod)

end RemovableSingularityLean.RemovalCriteria
