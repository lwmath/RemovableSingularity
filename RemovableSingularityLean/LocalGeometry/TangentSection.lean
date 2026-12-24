/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.TangentInverse
public import RemovableSingularityLean.LocalGeometry.TangentVariation
public import RemovableSingularityLean.LocalGeometry.TangentLift
import Mathlib.Tactic.Linarith

/-!
# A uniform C² section of the projection

§2. Local inversion identifies the continuous straight-lift
section near every point. It also proves that the image contains
a relative surface neighborhood at every point of the section.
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

/-- A continuous right inverse coincides locally with the C² inverse.
The local image is a neighborhood for the topology of the whole surface. -/
theorem tangent_section_regular (hS : embedded_surface S) (hn : ‖n‖ = 1)
    (hp : ∀ v, i (P v) + ⟪n, v⟫ • n = v) (hF : ContinuousOn F (ball 0 L))
    (hm : ∀ z ∈ ball 0 L, F z ∈ S ∧ P (F z) - P x = z)
    (ha : a ∈ ball 0 L) (ht : 31 / 32 ≤ tangentCosine S n (F a)) :
    ContDiffAt ℝ 2 F a ∧ F '' ball 0 L ∈ 𝓝[S] (F a) := by
  obtain ⟨hy, he⟩ := hm _ ha
  obtain ⟨g, _, _, hg, _, _, _, hleft⟩ := exists_tangent_inverse hS hy hn hp ht x
  rw [he] at hg
  have hb := isOpen_ball.mem_nhds ha
  have hlim : Tendsto F (𝓝 a) (𝓝[S] (F a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hF.continuousAt hb,
      (eventually_mem_set.mpr hb).mono fun _ hz => (hm _ hz).1⟩
  have hmatch : F =ᶠ[𝓝 a] g := by
    filter_upwards [hlim.eventually hleft, hb] with z hz hz'
    rw [(hm _ hz').2] at hz
    exact hz.symm
  have hQ : Tendsto (fun z => P z - P x) (𝓝[S] F a) (𝓝 a) := by
    have hc := (P.continuous.sub (continuous_const (y := P x))).continuousWithinAt
      (s := S) (x := F a)
    change Tendsto (fun z => P z - P x) (𝓝[S] F a) (𝓝 (P (F a) - P x)) at hc
    rwa [he] at hc
  refine ⟨hg.congr_of_eventuallyEq hmatch, ?_⟩
  filter_upwards [hQ hb, hQ.eventually hmatch, hleft] with z hz hz' hz''
  exact ⟨_, hz, hz'.trans hz''⟩

theorem lipschitz_tangent_projection (hP : ‖P‖ ≤ 1) (x : Space) :
    LipschitzWith 1 (fun z => P z - P x) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm, sub_sub_sub_cancel_right, ← map_sub, dist_eq_norm, NNReal.coe_one, one_mul]
  exact (P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)

/-- The chart disk and the captured intrinsic ball use the same radius.
The construction requires a compact container only for the open ball. -/
theorem exists_controlled_tangent_section (hS : embedded_surface S) (hx : x ∈ S)
    (hk : IsCompact K) (hKS : K ⊆ S) (hr : 0 < R)
    (hi : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R → q ∈ K)
    (hC : 0 ≤ C) (hcurv : ∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal R →
      gapBaseCurvature S q ≤ C)
    (hs : (C + 1) * R ≤ 1 / 32)
    (hp : ∀ v, i (P v) + ⟪gapBaseNormal S x x, v⟫ • gapBaseNormal S x x = v) (hP : ‖P‖ ≤ 1) :
    ∃ F : Plane → Space, F 0 = x ∧ ContDiffOn ℝ 2 F (ball 0 (R / 4)) ∧
      (∀ a ∈ ball 0 (R / 4), F a ∈ S ∧ P (F a) - P x = a ∧
        intrinsicEDist S x (F a) < ENNReal.ofReal R ∧
        F '' ball 0 (R / 4) ∈ 𝓝[S] (F a) ∧ 31 / 32 ≤ tangentCosine S (gapBaseNormal S x x) (F a)) ∧
      (∀ q ∈ S, intrinsicEDist S x q < ENNReal.ofReal (R / 4) → F (P q - P x) = q) := by
  have hn := norm_gapBaseNormal hS hx
  have ht (q : Space) (hq : intrinsicEDist S x q < ENNReal.ofReal R) :
      31 / 32 ≤ tangentCosine S (gapBaseNormal S x x) q := by
    linarith [tangentCosine_intrinsic hS hx hC hcurv hq]
  obtain ⟨F, h0, hc, hm, hshort⟩ := exists_tangentLiftSection hx hr
    (lipschitz_tangent_projection hP x) (sub_self _) hk hKS hi (by
      intro q hq hq'
      obtain ⟨g, r, hr, _, hL, hg, he, hl⟩ :=
        exists_tangent_inverse hS hq hn hp (ht q hq') x
      exact ⟨g, r, hr, hL, hg, he, hl⟩)
  have hreg (a : Plane) (ha : a ∈ ball 0 (R / 4)) :=
    tangent_section_regular hS hn hp hc (fun z hz => ⟨(hm z hz).1, (hm z hz).2.1⟩)
      ha (ht _ (hm a ha).2.2)
  exact ⟨F, h0, fun a ha => (hreg a ha).1.contDiffWithinAt, fun a ha =>
    ⟨(hm a ha).1, (hm a ha).2.1, (hm a ha).2.2, (hreg a ha).2, ht _ (hm a ha).2.2⟩, hshort⟩

end RemovableSingularityLean.LocalGeometry
