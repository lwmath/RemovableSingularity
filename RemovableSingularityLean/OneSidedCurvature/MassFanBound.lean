/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFanCover
public import RemovableSingularityLean.OneSidedCurvature.MassCellBound

/-!
# Weighted cell bound without a cut locus hypothesis

§4. Start with a unit speed family that includes the local
minimizing geodesics. The angle interval omits one seam. The family
is allowed to overlap and to run past its minimizing lengths.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology MeasureTheory LocalGeometry
open scoped ENNReal RealInnerProductSpace

local notation "Q" => ℝ × ℝ

theorem mass_fan_bound (s c : ℝ) (hs : 2 < s) (hc : 0 < c) (hc' : c ≤ 1 / 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S U K C : Set E3} {rank : E3 → ℕ} {t H a : ℝ} {z : E3}
      {w : E3 → ℝ} {P : Q → E3} {A : Set Q} {j : Q → ℝ} {v : ℝ → E3},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      embedded_surface S → proper_in S U → IsOpen U → IsCompact K → K ⊆ U →
      C.Finite → z ∈ C → (∀ b ∈ C, massCell S C rank t b ⊆ S ∩ K) →
      0 < t → 0 ≤ H → H * (2 * t) ^ 2 ≤ 1 / 8 →
      MeasurableSet M → 1 / (2 * t) < κ z →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) → y ∈ M ∧ κ y ≤ 2 * κ z) →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) → κ z / 2 ≤ κ y) →
      (∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) →
      IsSigmaCompact A → InjOn v (Prod.snd '' A) →
      (∀ r ∈ Ioo 0 (2 * t), DifferentiableAt ℝ P (r,a)) →
      (∀ T ∈ Ioo 0 (2 * t), ∀ γ : ℝ → E3, γ 0 = z → MapsTo γ (Icc 0 T) M →
        LipschitzOnWith 1 γ (Icc 0 T) → δ z (γ T) = ENNReal.ofReal T →
        IsLocallyUnitGeodesic S γ T → ∃ θ, ((T,θ) ∈ A ∨ θ = a) ∧ γ T = P (T,θ)) →
      (∀ θ ∈ Prod.snd '' A, ∃ R, c / κ z < R ∧ (R,θ) ∈ A ∧
        δ z (P (R,θ)) = ENNReal.ofReal R) →
      (∀ q ∈ A, let γ := fun r => P (r,q.2)
        let b := fun r => j (r,q.2)
        0 < q.1 ∧ q.1 ≤ 2 * t ∧ (∀ r ∈ Ioc 0 q.1, (r,q.2) ∈ A) ∧
        γ 0 = z ∧ HasDerivAt γ (v q.2) 0 ∧
        ∃ d k : ℝ → ℝ, b 0 = 0 ∧ d 0 = 1 ∧ ContinuousOn k (Icc 0 q.1) ∧
          ∀ u ∈ Icc 0 q.1, HasDerivAt b (d u) u ∧ HasDerivAt d (-k u * b u) u ∧
            k u ≤ H ∧ |k u| ≤ κ (γ u) ^ 2 ∧ ContDiffAt ℝ 1 γ u ∧
            (∀ᶠ r in 𝓝 u, γ r ∈ S) ∧ ‖deriv γ u‖ = 1) →
      (∀ q ∈ A, let L := fderiv ℝ P q
        ContDiffAt ℝ 1 P q ∧ ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
        ⟪L (0,1), L (0,1)⟫ = j q ^ 2) →
      (∫⁻ y in M, ENNReal.ofReal (|w y| ^ s) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (B * t ^ s) * ∫⁻ y in M, massEnergy S s w y ∂surfaceMeasure E3 := by
  obtain ⟨B,hB,hest⟩ := mass_cell_bound s c hs hc hc'
  refine ⟨B,hB,?_⟩
  intro S U K C rank t H a z w P A j v κ δ M hS hp ho hk hku hC hz hsub
    ht hH hshort hM hq hcore hmin hw hA hin hseam hgeo hreach hray hg
  let D := massMinParams S z P A
  have hd (q) (h : q ∈ A) := (hg q h).1.differentiableAt one_ne_zero
  have hspeed (q) (h : q ∈ A) :
      MapsTo (fun r => P (r,q.2)) (Icc 0 q.1) S ∧
      LipschitzOnWith 1 (fun r => P (r,q.2)) (Icc 0 q.1) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hjac⟩ := hray q h
    exact mass_fan_speed fun r hr => (hjac r hr).2.2.2.2
  have hm : MapsTo P A S := fun q h =>
    (hspeed q h).1 (right_mem_Icc.mpr (hray q h).1.le)
  have hD : IsSigmaCompact D := mass_params_sigma hS hA hm
    (fun q h => (hd q h).continuousAt.continuousWithinAt)
  have hi : InjOn P (massBeforeCut D) := by
    refine mass_injective_before_cut (D := D) (P := P) (z := z) hS hp ho ?_ (hin.mono (image_mono (fun _ h => h.1)))
      (fun q h => (hray q h.1).2.2.2.2.1)
    exact fun q h => ⟨(hray q h.1).1,(hray q h.1).2.2.2.1,
      (hspeed q h.1).1,(hspeed q h.1).2,h.2⟩
  have hcov := mass_fan_coverage hS hp ho hk hku hC hz hsub hA hm hd hseam hgeo
  refine hest (j := j) hS ht hH hshort hq hcore hmin hw ?_ hM hcov
    (mass_before_cut hD).1 hi (fun q h => (hg q h.1.1).1)
    (fun q h => ⟨(hray q h.1.1).2.1,(hg q h.1.1).2⟩)
  intro θ γ I b hI
  have hseg (R) (h : (R,θ) ∈ D) := mass_params_section h
    (hray _ h.1).2.2.1 (hray _ h.1).2.2.2.1 (hspeed _ h.1).1 (hspeed _ h.1).2
  obtain ⟨r,hr⟩ := hI
  obtain ⟨R,hR,hRA,hδ⟩ := hreach θ ⟨(r,θ),hr.1.1,rfl⟩
  refine ⟨fun u hu => (hseg R ⟨hRA,hδ⟩).1 u ⟨hu.1,hu.2.trans_lt hR⟩,?_,?_⟩
  · intro l hl
    refine ⟨(hray _ hl.1.1).1,?_,(hseg l hl.1).2⟩
    obtain ⟨T,hlT,hT⟩ := hl.2
    exact fun u hu => (hseg T hT).1 u ⟨hu.1,hu.2.trans_lt hlT⟩
  · exact fun l hl => (hray _ hl.1.1).2.2.2.2.2

end RemovableSingularityLean.OneSidedCurvature
