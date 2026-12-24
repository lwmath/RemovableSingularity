/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeChordBounds
public import RemovableSingularityLean.OneSidedCurvature.HigherWindowStability
import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Scalar stability from geometric stability on open patches

§2 and §4. Choose one interior window around the
relative support of each test. The orientation may be chosen separately
in each window. Properness supplies compact relative support for the
ambient C¹ tests used in higher integrability.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Metric Set Filter Topology LocalGeometry RemovalCriteria MeasureTheory
open scoped RealInnerProductSpace ContDiff

local notation "D" => fderiv ℝ
local notation "Ω" => ball (0 : E3) 1
local notation "K" => closedBall (0 : E3) (1 / 2)
local notation "μ" => surfaceMeasure E3

variable {F : E3 → E3 → ℝ} {l L : ℝ} {S U : Set E3}
    (hl : 0 < l) (hb : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w)

include hf in
/-- Uniform joint derivative bounds on the compact set of positions
and unit normals. The choice does not involve the patch. -/
theorem higher_stability_bounds :
    ∃ L : ℝ, 0 < L ∧ ∀ y ∈ K, ∀ n : E3, ‖n‖ = 1 →
      ‖D (D (Function.uncurry F)) (y,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,n)‖ ≤ L := by
  let T := K ×ˢ sphere (0 : E3) 1
  have hc : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have h (z) (hz : z ∈ T) : ContDiffAt ℝ 3 (Function.uncurry F) z := by
    have hu : K ⊆ Ω := closedBall_subset_ball (by norm_num)
    exact hf z.1 (hu hz.1) _ (norm_ne_zero_iff.mp
      ((mem_sphere_zero_iff_norm.mp hz.2).trans_ne one_ne_zero))
  have h₂ : ContinuousOn (iteratedFDeriv ℝ 2 (Function.uncurry F)) T :=
    fun z hz => ((h z hz).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have h₃ : ContinuousOn (iteratedFDeriv ℝ 3 (Function.uncurry F)) T :=
    fun z hz => ((h z hz).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn h₂
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn h₃
  simp only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at hA
  refine ⟨max 1 (max A B),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro y hy n hn
  have ht : (y,n) ∈ T := ⟨hy,mem_sphere_zero_iff_norm.mpr hn⟩
  exact ⟨(hA _ ht).trans (le_max_of_le_right (le_max_left _ _)),
    (hB _ ht).trans (le_max_of_le_right (le_max_right _ _))⟩

private theorem higher_restrict_support {W k : Set E3} {φ : E3 → ℝ}
    (hk : IsCompact k) (hsub : k ⊆ W) (hφ : ∀ y ∈ W, φ y ≠ 0 → y ∈ k) :
    HasCompactSupport (W.domRestrict φ) := by
  have hc : IsCompact ((Subtype.val : W → E3) ⁻¹' k) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · exact hk
    · exact fun y hy => ⟨⟨y,hsub hy⟩,rfl⟩
  exact HasCompactSupport.of_support_subset_isCompact hc fun x hx => hφ x x.property hx

include hl hb hh hf hell in
/-- The estimate for every Lipschitz test with compact relative support.
Only an orientation near the support is needed for each test. -/
theorem higher_patch_stability
    (hL : 0 ≤ L)
    (hjet : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 →
      ‖D (D (Function.uncurry F)) (y,n)‖ ≤ L ∧
      ‖iteratedFDeriv ℝ 3 (Function.uncurry F) (y,n)‖ ≤ L)
    (hs : embedded_surface S) (hsub : S ⊆ U) (ho : IsOpen U) (hu : U ⊆ Ω)
    (hstat : stationary F S U) (hstable : stable F S U)
    (hor : ∀ W : Set E3, IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      ∃ N : E3 → E3, ContinuousOn N (S ∩ W) ∧ ∀ y ∈ S ∩ W, euclideanUnitNormal S y (N y))
    (φ : E3 → ℝ) (hkφ : HasCompactSupport ((S ∩ U).domRestrict φ))
    (hLip : ∃ C, LipschitzOnWith C φ (S ∩ U)) :
    (∫ y in S ∩ U, gapBaseCurvature S y ^ 2 * φ y ^ 2 ∂μ) ≤
      ((L ^ 2 / l + 3 * L) / (l / 2)) *
        (∫ y in S ∩ U, ‖gapBaseGradient S φ y‖ ^ 2 + φ y ^ 2 ∂μ) := by
  let k := Subtype.val '' tsupport ((S ∩ U).domRestrict φ)
  have hk : IsCompact k := hkφ.isCompact.image continuous_subtype_val
  have hm : k ⊆ S ∩ U := Subtype.coe_image_subset _ _
  have hφ y (hy : y ∈ S ∩ U) (h : φ y ≠ 0) : y ∈ k :=
    ⟨⟨y,hy⟩,subset_tsupport _ (show (⟨y,hy⟩ : (S ∩ U : Set E3)) ∈ Function.support
      ((S ∩ U).domRestrict φ) from h),rfl⟩
  obtain ⟨W,hW,hkW,hWU,hc⟩ := exists_open_between_and_isCompact_closure hk ho
    (hm.trans inter_subset_right)
  have hsw : S ∩ W ⊆ S ∩ U := inter_subset_inter (Subset.refl _) (subset_closure.trans hWU)
  have hkw : k ⊆ S ∩ W := fun _ h => ⟨(hm h).1,hkW h⟩
  have hφW := higher_restrict_support hk hkw (fun y hy => hφ y (hsw hy))
  obtain ⟨N,hN,hn⟩ := hor W hW hc hWU
  obtain ⟨C,hC⟩ := hLip
  have hest := higher_window_stability hl hb hh hf hell hs hsub ho hu hstat hstable
    hW hc hWU hN hn hL (fun y hy => (hjet y (hsw hy).2 _ (hn y hy).1).1)
    (fun y hy => (hjet y (hsw hy).2 _ (hn y hy).1).2) φ hφW ⟨C,hC.mono hsw⟩
  have hz (y) (hy : y ∈ (S ∩ U) \ (S ∩ W)) :
      φ y = 0 ∧ gapBaseGradient S φ y = 0 := by
    have hnot : y ∉ k := fun h => hy.2 (hkw h)
    have he : φ =ᶠ[𝓝[S] y] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hnot)] with z hz hz'
      exact not_ne_iff.mp (mt (hφ z ⟨hz,hsub hz⟩) hz')
    exact ⟨he.self_of_nhdsWithin hy.1.1,by
      simp [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hy.1.1]⟩
  have hmeas := (measurableSet_gap_surface hs).inter ho.measurableSet
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsw
      (fun y hy => by simp [(hz y hy).1]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsw
      (fun y hy => by simp [(hz y hy).1,(hz y hy).2])]
  exact hest

theorem higher_stability_of_stable_uniform {l J₀ : ℝ} (hl : 0 < l) (hJ₀ : 0 < J₀) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {F : E3 → E3 → ℝ},
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n) →
      (∀ y ∈ Ω, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z) →
      (∀ y ∈ Ω, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z)) →
      (∀ y ∈ Ω, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n,w⟫ = 0 →
        l * ‖w‖ ^ 2 ≤ D (D (F y)) n w w) →
      tubeChordBounds F J₀ →
      ∀ {S U : Set E3},
      embedded_surface S → proper_in S U → IsOpen U → U ⊆ K →
      stationary F S U → stable F S U →
      (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
          ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
            ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
      ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ y in S ∩ U, gapBaseCurvature S y ^ 2 * φ y ^ 2 ∂μ) ≤
          Cs * (∫ y in S ∩ U, ‖gapBaseGradient S φ y‖ ^ 2 + φ y ^ 2 ∂μ) := by
  refine ⟨(J₀ ^ 2 / l + 3 * J₀) / (l / 2),by positivity,?_⟩
  intro F hb hh hf hell hjoint
    S U hs hp ho hu hstat hstable hor φ hc hk hφ
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hc one_ne_zero
  refine higher_patch_stability hl hb hh hf hell hJ₀.le
    (fun y hy n hn => (hjoint y (hu hy) n (by rw [hn]; constructor <;> norm_num)).2)
    hs hp.1 ho (hu.trans (closedBall_subset_ball (by norm_num))) hstat hstable hor φ ?_
    ⟨C,hC.lipschitzOnWith⟩
  · refine higher_restrict_support (hp.isCompact_inter hk hφ)
      (inter_subset_inter (Subset.refl _) hφ) ?_
    exact fun y hy h => ⟨hy.1,subset_tsupport φ h⟩

include hl hb hh hf hell in
/-- The scalar stability input to higher integrability. The constant
is fixed before all open patches, orientations and ambient tests. -/
theorem higher_stability_of_stable :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ {S U : Set E3},
      embedded_surface S → proper_in S U → IsOpen U → U ⊆ K →
      stationary F S U → stable F S U →
      (∀ V : Set E3, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
          ∃ N : E3 → E3, ContinuousOn N (S ∩ V) ∧
            ∀ y ∈ S ∩ V, euclideanUnitNormal S y (N y)) →
      ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ y in S ∩ U, gapBaseCurvature S y ^ 2 * φ y ^ 2 ∂μ) ≤
          Cs * (∫ y in S ∩ U, ‖gapBaseGradient S φ y‖ ^ 2 + φ y ^ 2 ∂μ) := by
  obtain ⟨J₀,hJ₀,hjoint⟩ := tube_chord_bounds_exists hf
  obtain ⟨Cs,hCs,h⟩ := higher_stability_of_stable_uniform hl hJ₀
  exact ⟨Cs,hCs,h hb hh hf hell hjoint⟩

end RemovableSingularityLean.OneSidedCurvature
