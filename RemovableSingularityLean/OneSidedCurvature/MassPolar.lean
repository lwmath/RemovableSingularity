/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassAngle
public import RemovableSingularityLean.OneSidedCurvature.MassRadial
public import RemovableSingularityLean.OneSidedCurvature.MassTest
public import RemovableSingularityLean.OneSidedCurvature.MassSection
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted mass in polar coordinates on the actual cell

§4. Restrict minimizing parameters to a nearest-center cell.
The right hand side uses the Hilbert–Schmidt curvature of the surface and
the intrinsic gradient of the relative C¹ test. A single graph chart for
the entire cell is unnecessary. The existence and area formula of the
polar parametrization are separate geometric steps.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Filter Topology MeasureTheory LocalGeometry RemovalCriteria
open scoped ENNReal ContDiff

/-- The integrand on the right of the small-radius estimate. -/
@[expose] noncomputable def massEnergy (S : Set E3) (s : ℝ) (w : E3 → ℝ) (x : E3) : ℝ≥0∞ :=
  ENNReal.ofReal (gapBaseCurvature S x ^ s * |w x| ^ s + ‖gapBaseGradient S w x‖ ^ s)

theorem mass_polar (s c : ℝ) (hs : 2 < s) (hc : 0 < c) (hc' : c ≤ 1 / 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S C : Set E3} {rank : E3 → ℕ} {t H : ℝ} {z : E3}
      {w : E3 → ℝ} {P : ℝ × ℝ → E3} {J : Set (ℝ × ℝ)} {j : ℝ × ℝ → ℝ},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      let D := J ∩ P ⁻¹' M
      let W := fun q => ENNReal.ofReal (|w (P q)| ^ s) * ENNReal.ofReal (j q)
      let G := fun q => massEnergy S s w (P q) * ENNReal.ofReal (j q)
      embedded_surface S → 0 < t → 0 ≤ H → H * (2 * t) ^ 2 ≤ 1 / 8 →
      1 / (2 * t) < κ z →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) → y ∈ M ∧ κ y ≤ 2 * κ z) →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) → κ z / 2 ≤ κ y) →
      (∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) →
      (∀ θ : ℝ, let γ := fun r => P (r, θ)
        let I := {r | (r, θ) ∈ J}
        let a := fun r => j (r, θ)
        I.Nonempty → Ioc 0 (c / κ z) ⊆ I ∧
          (∀ v ∈ I, 0 < v ∧ Ioc 0 v ⊆ I ∧ ∀ u ∈ Icc 0 v,
            γ u ∈ S ∧ δ z (γ u) = ENNReal.ofReal u ∧ δ z (γ v) = δ z (γ u) + δ (γ u) (γ v)) ∧
          ∀ R ∈ I, ∃ d K : ℝ → ℝ, a 0 = 0 ∧ d 0 = 1 ∧ ContinuousOn K (Icc 0 R) ∧
            ∀ u ∈ Icc 0 R, HasDerivAt a (d u) u ∧ HasDerivAt d (-K u * a u) u ∧
              K u ≤ H ∧ |K u| ≤ κ (γ u) ^ 2 ∧ ContDiffAt ℝ 1 γ u ∧
              (∀ᶠ v in 𝓝 u, γ v ∈ S) ∧ ‖deriv γ u‖ = 1) →
      MeasurableSet D → AEMeasurable W (volume.restrict D) → AEMeasurable G (volume.restrict D) →
      (∫⁻ q in D, W q) ≤ ENNReal.ofReal (B * t ^ s) * ∫⁻ q in D, G q := by
  obtain ⟨A,hA,hint⟩ := mass_radial s c hs hc (by linarith)
  refine ⟨A * 2 ^ s,by positivity,?_⟩
  intro S C rank t H z w P J j κ δ M D W G hS ht hH hshort hq hcore hmin hw hdata hD hW hG
  rw [mul_assoc,← Real.mul_rpow zero_le_two ht.le]
  refine mass_angle_fubini hD hW hG ?_
  intro θ
  let γ := fun r => P (r, θ)
  let I := {r | (r, θ) ∈ J}
  let a := fun r => j (r, θ)
  refine hint (2 * t) (I ∩ γ ⁻¹' M) a (w ∘ γ) (massEnergy S s w ∘ γ) (by positivity) ?_
  intro r hr
  obtain ⟨hI,hray,hjac⟩ := hdata θ ⟨r,hr.1⟩
  obtain ⟨R,hr',hsub,hR,hRT,hcR,hmap,hbase⟩ :=
    mass_section ht hc hc' hq hcore hmin hI hray hr
  obtain ⟨d,K,hj,hd,hk,h⟩ := hjac R hR
  have hq₀ : 0 < κ z := lt_trans (by positivity) hq
  have hγ : ContinuousOn γ (Icc 0 R) :=
    fun u hu => (h u hu).2.2.2.2.1.continuousAt.continuousWithinAt
  have htest (u) (hu : u ∈ Icc 0 R) :=
    mass_test_deriv hS (h u hu).2.2.2.2.1 (h u hu).2.2.2.2.2.1
      (h u hu).2.2.2.2.2.2 (hw _ (hmap hu))
  have hκ : ContinuousOn (κ ∘ γ) (Icc 0 R) :=
    (continuousOn_gapBaseCurvature hS).comp hγ (fun _ hu => (hmap hu).1)
  have ht' : 0 < 2 * t := by positivity
  refine ⟨R,κ z,H,K,d,κ ∘ γ,deriv (w ∘ γ),hr',hsub,hj,hd,fun u hu => (h u hu).1,
    fun u hu => (h u hu).2.1,hk,hκ,hH,fun u hu => (h u hu).2.2.1,
    fun u hu => (h u hu).2.2.2.1,fun _ _ => gapBaseCurvature_nonneg _ _,?_,hRT,hq₀,
    ((div_lt_iff₀ ht').mp hq).le,hcR,hbase,fun u hu => (htest u hu).1.continuousWithinAt,
    fun u hu => (htest u hu).2.1,?_⟩
  · have hR₀ := hr'.1.trans_le hr'.2
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR₀.le ht'.le).mpr hRT) hH).trans hshort
  · intro u hu
    exact ENNReal.ofReal_le_ofReal (add_le_add_right
      (Real.rpow_le_rpow (abs_nonneg _) (htest u (Ioc_subset_Icc_self hu)).2.2
        (zero_le_two.trans hs.le)) _)

end RemovableSingularityLean.OneSidedCurvature
