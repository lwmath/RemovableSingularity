/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentHessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A controlled tangent graph over a fixed fraction of the ball

§2. The chart faces the chosen central normal. The image is
relatively open in the entire surface, even if other sheets occur
nearby. Both the graph domain and the captured intrinsic ball use
the same radius.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

open OneSidedCurvature Metric
open scoped ENNReal NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Space" => EuclideanSpace ℝ (Fin 3)

variable {S K : Set Space} {x y n : Space} {f : Space → ℝ} {C R L : ℝ}

variable {i : Plane →ₗᵢ[ℝ] Space} {P : Space →L[ℝ] Plane} {m : Space}

variable {F : Plane → Space} {a : Plane}

variable {u : Plane → ℝ}

/-- A tangent graph and its projection with quantitative first and
second derivative bounds, using the original surface distance. -/
@[expose] def IsTangentGraphDisk (S : Set Space) (x : Space) (i : Plane →ₗᵢ[ℝ] Space)
    (n : Space) (u : Plane → ℝ) (r H : ℝ) : Prop :=
  let G := tangentGraph x i n u
  let B := ball (0 : Plane) r
  ‖n‖ = 1 ∧ (∀ v, ⟪n, i v⟫ = 0) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
  ContDiffOn ℝ 2 u B ∧ (∀ a ∈ B, ‖fderiv ℝ u a‖ ≤ 4 / 3) ∧
  (∀ a ∈ B, ‖fderiv ℝ (fderiv ℝ u) a‖ ≤ H) ∧
  ∃ P : Space →L[ℝ] Plane, ‖P‖ ≤ 1 ∧ (∀ v, i (P v) + ⟪n, v⟫ • n = v) ∧
    (∀ a ∈ B, G a ∈ S ∧ P (G a) - P x = a ∧ ‖fderiv ℝ G a‖ ≤ 4 / 3 ∧
      G '' B ∈ 𝓝[S] (G a) ∧ intrinsicEDist S x (G a) < ENNReal.ofReal (4 * r)) ∧
    ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal r → P q - P x ∈ B ∧ G (P q - P x) = q

/-- Linear projection puts every short intrinsic endpoint in the disk. -/
theorem mem_tangent_disk_of_intrinsicEDist_lt (hP : ‖P‖ ≤ 1)
    (hy : intrinsicEDist S x y < ENNReal.ofReal R) : P y - P x ∈ ball 0 R := by
  have he := (edist_le_intrinsicEDist _ _ _).trans_lt hy
  rw [edist_dist, dist_comm x y, dist_eq_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (norm_nonneg _)] at he
  rw [mem_ball_zero_iff, ← map_sub]
  exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans_lt he

theorem exists_tangent_disk_of_small_curvature (hS : embedded_surface S) (hx : x ∈ S)
    (hk : IsCompact K) (hKS : K ⊆ S) (hr : 0 < R)
    (hi : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R → q ∈ K)
    (hC : 0 ≤ C) (hcurv : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R →
      gapBaseCurvature S q ≤ C)
    (hs : (C + 1) * R ≤ 1 / 32) :
    ∃ (i : Plane →ₗᵢ[ℝ] Space) (u : Plane → ℝ),
      IsTangentGraphDisk S x i (gapBaseNormal S x x) u (R / 4) (8 * C) := by
  let n := gapBaseNormal S x x
  have hn := norm_gapBaseNormal hS hx
  obtain ⟨i, P, ho, hP, hp⟩ := exists_tangent_frame hn
  obtain ⟨F, h0, hc, hm, hshort⟩ :=
    exists_controlled_tangent_section hS hx hk hKS hr hi hC hcurv hs hp hP
  obtain ⟨u, hu0, hu, he⟩ := tangentGraph_height hp hc h0 (fun _ ha => (hm _ ha).2.1)
  let G := tangentGraph x i n u
  let B := ball (0 : Plane) (R / 4)
  have hB : IsOpen B := isOpen_ball
  have hg (a : Plane) (ha : a ∈ B) : G a ∈ S ∧ P (G a) - P x = a ∧
      intrinsicEDist S x (G a) < ENNReal.ofReal R ∧
      G '' B ∈ 𝓝[S] (G a) ∧ 31 / 32 ≤ tangentCosine S n (G a) := by
    have he' : G a = F a := he ha
    have him : G '' B = F '' B := he.image_eq
    rw [he', him]
    exact hm _ ha
  have hnear (a : Plane) (ha : a ∈ B) : ∀ᶠ z in 𝓝 a, G z ∈ S ∧ P (G z) - P x = z :=
    (hB.eventually_mem ha).mono fun _ hz => ⟨(hg _ hz).1, (hg _ hz).2.1⟩
  have hd (a : Plane) (ha : a ∈ B) := (hu.contDiffAt (hB.mem_nhds ha)).differentiableAt
    (by decide)
  have hbound (a : Plane) (ha : a ∈ B) : ‖fderiv ℝ G a‖ ≤ 4 / 3 :=
    tangent_section_deriv hS hn hp (differentiableAt_tangentGraph x i n (hd _ ha))
      (hnear _ ha) (hg _ ha).2.2.2.2
  have hzero : (0 : Plane) ∈ B := mem_ball_self (by positivity)
  refine ⟨i, u, hn, ho, hu0, tangentGraph_slope_zero hS hx rfl ho (hd _ hzero) hu0
    ((hnear _ hzero).mono fun _ hz => hz.1), hu, fun a ha =>
    norm_fderiv_height_le hn ho (hd a ha) (hbound a ha), ?_, P, hP, hp, ?_, ?_⟩
  · intro a ha
    obtain ⟨hm', _, hlt, _, ht⟩ := hg a ha
    exact norm_tangentGraph_hessian_le hS (hu.contDiffAt (hB.mem_nhds ha))
      ((hnear a ha).mono fun _ hz => hz.1) ht hC (hcurv _ hm' hlt) (hbound a ha)
  · intro a ha
    obtain ⟨hm', he', hlt, hv, _⟩ := hg a ha
    exact ⟨hm', he', hbound a ha, hv, by rwa [show 4 * (R / 4) = R by ring]⟩
  · intro q hq hlt
    have hb := mem_tangent_disk_of_intrinsicEDist_lt hP hlt
    exact ⟨hb, (he hb).trans (hshort q hq hlt)⟩

end RemovableSingularityLean.LocalGeometry
