/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteGreatCircle
public import RemovableSingularityLean.RemovalCriteria.WhiteBoundaryJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small boundary heights on the cylindrical cuts of the ends

§3. Choose one plane for the entire inner sphere. Along
each radial trajectory its tilt stays small on the band. Together
with the vanishing radial normal component this bounds the rescaled
height uniformly on the full inner piece, including the cylindrical cut.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Metric Set FiniteGenus LocalGeometry
open scoped RealInnerProductSpace

variable {S : Set E3}

/-- Resolve the height in a fixed unit direction into its tangent
and normal contributions at the point of the surface. -/
theorem white_height_of_tilt (hs : embedded_surface S) {z n : E3} {δ : ℝ}
    (hz : z ∈ S) (hz0 : 0 < ‖z‖) (hn : ‖n‖ = 1)
    (ha : ∀ ν φ, normal_chart S z ν φ → |⟪z, ν⟫| / ‖z‖ < δ) :
    |⟪z, n⟫| ≤ (‖surfaceProjection hs z n‖ + δ) * ‖z‖ := by
  obtain ⟨ν, φ, hφ⟩ := exists_normal_chart hs hz
  have hm : |⟪n, ν⟫| ≤ 1 := by
    simpa only [hn, hφ.1, mul_one] using abs_real_inner_le_norm n ν
  have he : ⟪z, n⟫ = ⟪z, surfaceProjection hs z n⟫ + ⟪n, ν⟫ * ⟪z, ν⟫ := by
    rw [hφ.project hs, inner_sub_right, real_inner_smul_right, sub_add_cancel]
  rw [he, add_mul, real_inner_comm (surfaceProjection hs z n) z]
  refine (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans ((div_lt_iff₀ hz0).mp (ha ν φ hφ)).le

private theorem return_to_half_radius (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0})) {R r : ℝ} (hR : R < 1)
    (hz : surface_critical S 0 R (fun y : E3 => ‖y‖ ^ 2 / 2) = ∅)
    (hr : 0 < r) (hrR : 2 * r < R) {z : E3} (hS : z ∈ S) (hu : ‖z‖ ≤ 2 * r) :
    ∃ x ∈ S ∩ sphere (0 : E3) (r / 2), whiteTravel hs R z x := by
  obtain ⟨F, _, hF⟩ := white_transport hs hp (by linarith) hR hz
  have he {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2 * r) : t ^ 2 / 2 ∈ Ioo (0 : ℝ) (R ^ 2 / 2) :=
    ⟨by positivity, div_lt_div_of_pos_right (pow_lt_pow_left₀ (ht'.trans_lt hrR) ht.le
      (by decide : 2 ≠ 0)) (by norm_num)⟩
  have hz0 := norm_pos_iff.mpr (show z ≠ 0 from (hp.1 hS).2)
  obtain ⟨hx, hx', htr⟩ := hF z ⟨hS, he hz0 hu⟩ _ (he (half_pos hr) (by linarith))
  exact ⟨_, ⟨hx.1, mem_sphere_zero_iff_norm.mpr ((sq_eq_sq₀ (norm_nonneg _) (half_pos hr).le).mp
    ((div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp hx'))⟩, htr⟩

private theorem inner_tilt (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {R r : ℝ} {n : E3}, R < 1 →
      surface_critical S 0 R (fun y : E3 => ‖y‖ ^ 2 / 2) = ∅ →
      0 < r → 2 * r < R → 2 * r < b → ‖n‖ = 1 →
      (∀ x ∈ S ∩ sphere (0 : E3) (r / 2), ‖surfaceProjection hs x n‖ ≤ ε / 8) →
      ∀ z ∈ S, ‖z‖ ≤ 2 * r →
        ‖surfaceProjection hs z n‖ * ‖z‖ ≤ ε / 2 * r ∧
        (r / 2 ≤ ‖z‖ → ‖surfaceProjection hs z n‖ ≤ ε / 4) := by
  obtain ⟨b, hb, hseg⟩ := white_radial_segment hs hp hdec (show 0 < ε / 24 by positivity)
  refine ⟨b, hb, ?_⟩
  intro R r n hR hz hr hrR hrb hn ht z hS hu
  obtain ⟨x, hx, htr⟩ := return_to_half_radius hs hp hR hz hr hrR hS hu
  have he := mem_sphere_zero_iff_norm.mp hx.2
  have hop := (surfaceProjection hs z - surfaceProjection hs x).le_opNorm n
  rw [sub_apply, hn, mul_one] at hop
  have ha := (norm_le_norm_sub_add (surfaceProjection hs z n) (surfaceProjection hs x n)).trans
    (add_le_add hop (ht x hx))
  rcases le_or_gt (r / 2) ‖z‖ with hl | hl
  · have hh := (hseg htr.symm (he.le.trans hl) (hu.trans_lt hrb)).2
    have hh' : ε / 24 * (‖z‖ - ‖x‖) / ‖x‖ ≤ ε / 8 := by
      rw [he, div_le_iff₀ (half_pos hr)]
      linarith only [mul_le_mul_of_nonneg_left hu hε.le]
    have hv : ‖surfaceProjection hs z n‖ ≤ ε / 4 := by linarith only [ha, hh, hh']
    exact ⟨(mul_le_mul hv hu (norm_nonneg _) (by positivity)).trans_eq (by ring), fun _ => hv⟩
  refine ⟨?_, fun h => (hl.not_ge h).elim⟩
  have hz0 := norm_pos_iff.mpr (show z ≠ 0 from (hp.1 hS).2)
  have hh := (hseg htr (hl.le.trans he.ge) (by linarith)).2
  rw [norm_sub_rev, le_div_iff₀ hz0, he] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right ha hz0.le,
    mul_le_mul_of_nonneg_left hu hε.le, mul_nonneg hε.le hz0.le, mul_pos hε hr]

/-- At every small scale a common plane gives each inner spherical
component a single boundary graph with height and first two angular
derivatives bounded by `ε * r`. The height estimate holds down to zero.
The regular window is fixed before the radius and the plane is fixed
before the component. -/
theorem white_end_graph (hs : embedded_surface S)
    (hp : proper_in S (ball 0 1 \ {0}))
    (hdec : Tendsto (fun z => ‖z‖ * gapBaseCurvature S z) (𝓝[S] 0) (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R ∈ Ioo (0 : ℝ) 1, surface_critical S 0 R (fun y : E3 => ‖y‖ ^ 2 / 2) = ∅ ∧
      ∀ r : ℝ, 0 < r → 2 * r < R →
      ∃ n : E3, ‖n‖ = 1 ∧
        (∀ z ∈ S, ‖z‖ ≤ 2 * r → |⟪z, n⟫| ≤ ε * r ∧
          (r / 2 ≤ ‖z‖ → ‖surfaceProjection hs z n‖ ≤ ε / 4)) ∧
        ∀ B : Set E3,
        B ⊆ S ∩ sphere (0 : E3) (r / 2) → IsCompact B → IsConnected B →
        (∀ x ∈ B, B ∈ 𝓝[S ∩ sphere (0 : E3) (r / 2)] x) →
        let Y := S ∩ {y | ‖y - ⟪y, n⟫ • n‖ = r}
        let C := {z ∈ Y | ‖z‖ ∈ Icc (r / 2) (2 * r) ∧ ∃ x ∈ B, whiteTravel hs R x z}
        ∃ (i : ℂ →ₗᵢ[ℝ] E3) (e : C ≃ₜ Circle) (w : Circle → ℝ),
          (∀ v : E3, ⟪v, n⟫ = 0 ↔ ∃ z, i z = v) ∧ Continuous w ∧
          (∀ u : Circle, (e.symm u).val = r • i u.val + w u • n) ∧
          (∀ u : Circle, |w u| ≤ ε * r) ∧
          let b := fun t => w (Circle.exp t)
          ContDiff ℝ 2 b ∧ ∀ t, |deriv b t| ≤ ε * r ∧ |deriv (deriv b) t| ≤ ε * r := by
  let δ := min (1 / 4) (ε / 10)
  have hδ : 0 < δ := by unfold δ; positivity
  have hdε : δ ≤ ε / 10 := min_le_right _ _
  have hd' : δ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨k, hk, hcurv⟩ := Metric.mem_nhdsWithin_iff.mp
    (hdec.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨d, _, hd, _, _, _, _, s, hs0, hsd, hcrit, _⟩ := white_radial_window hs hp hdec
  obtain ⟨a, ha, hangle⟩ := Metric.mem_nhdsWithin_iff.mp
    ((white_radial_angle hs hp hdec).2 (δ / 4) (by positivity))
  obtain ⟨b, hb, hband⟩ := inner_tilt hs hp hdec hδ
  obtain ⟨c, hc, hgraph⟩ := white_boundary_graph hs hp hdec
  obtain ⟨t, ht, htilt⟩ := Metric.mem_nhdsWithin_iff.mp
    (white_uniform_tilt hs hp hdec (min (1 / 16) (δ / 8)) (by positivity))
  obtain ⟨R, hR, hsmall⟩ := exists_between (lt_min hs0 (lt_min ha (lt_min hb (lt_min hc (lt_min ht hk)))))
  simp only [lt_min_iff] at hsmall
  obtain ⟨hRs, hRa, hRb, hRc, hRt, hRk⟩ := hsmall
  have hR1 := hRs.trans (hsd.trans hd)
  have hz : surface_critical S 0 R (fun y : E3 => ‖y‖ ^ 2 / 2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (eq_empty_iff_forall_notMem.mp hcrit x)
      ⟨⟨hx.1.1, closedBall_subset_closedBall hRs.le hx.1.2⟩, hx.2⟩
  refine ⟨R, ⟨hR, hR1⟩, hz, ?_⟩
  intro r hr hrR
  have hr' : r / 2 ∈ ball (0 : ℝ) t := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith only [hr, hrR, hRt]
  obtain ⟨n, hn, htilt'⟩ := htilt ⟨hr', half_pos hr⟩
  have hinner (z) (hS : z ∈ S) (hu : ‖z‖ ≤ 2 * r) :
      |⟪z, n⟫| ≤ δ * r ∧ (r / 2 ≤ ‖z‖ → ‖surfaceProjection hs z n‖ ≤ δ / 4) := by
    obtain ⟨hsmall', houter⟩ := hband hR1 hz hr hrR (hrR.trans hRb) hn
      (fun x hx => (le_min_iff.mp (htilt' x hx)).2) z hS hu
    have ha' := hangle ⟨mem_ball_zero_iff.mpr (hu.trans_lt (hrR.trans hRa)), hS⟩
    have hz0 := norm_pos_iff.mpr (show z ≠ 0 from (hp.1 hS).2)
    refine ⟨(white_height_of_tilt hs hS hz0 hn ha').trans ?_, houter⟩
    linarith only [hsmall', mul_le_mul_of_nonneg_left hu hδ.le]
  have hδε : δ ≤ ε := by linarith
  refine ⟨n, hn, fun z hS hu => ⟨(hinner z hS hu).1.trans
    (mul_le_mul_of_nonneg_right hδε hr.le), fun hl =>
      ((hinner z hS hu).2 hl).trans (by linarith)⟩, ?_⟩
  intro B hB hcompact hconn hopen Y C
  obtain ⟨i, e, w, hi, hwc, hw⟩ := hgraph hr (hrR.trans hRc) hrR hR1 hz
    hB hcompact hconn hopen hn (fun x hx => (le_min_iff.mp (htilt' x (hB hx))).1)
  refine ⟨i, e, w, hi, hwc, hw, ?_, ?_⟩
  case refine_2 =>
    have htrace (u : Circle) :
        let z := r • i u.val + w u • n
        z ∈ S ∧ ‖surfaceProjection hs z n‖ ≤ δ ∧ r * gapBaseCurvature S z ≤ δ := by
      rw [← hw u]
      intro z
      have hzC : z ∈ C := (e.symm u).property
      have hl := hzC.2.1.1
      have hu := hzC.2.1.2
      have h₁ := (hinner z hzC.1.1 hu).2 hl
      have h₂ : ‖z‖ * gapBaseCurvature S z < δ / 2 :=
        hcurv ⟨mem_ball_zero_iff.mpr (hu.trans_lt (hrR.trans hRk)), hzC.1.1⟩
      exact ⟨hzC.1.1, by linarith only [h₁, hδ],
        by linarith only [h₂, mul_le_mul_of_nonneg_right hl (gapBaseCurvature_nonneg S z)]⟩
    obtain ⟨hcd, hj⟩ := white_boundary_jet hs hn hr hd' i hi w hwc htrace
    exact ⟨hcd, fun t => ⟨(hj t).1.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le),
      (hj t).2.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)⟩⟩
  intro u
  let z := (e.symm u).val
  have hzu : ⟪z, n⟫ = w u := by
    rw [show z = _ from hw u, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      (hi _).mpr ⟨u.val, rfl⟩, real_inner_self_eq_norm_sq, hn, one_pow, mul_zero, zero_add, mul_one]
  rw [← hzu]
  have hzC : z ∈ C := (e.symm u).property
  exact (hinner z hzC.1.1 hzC.2.1.2).1.trans (mul_le_mul_of_nonneg_right hδε hr.le)

end RemovableSingularityLean.RemovalCriteria
