/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRayCell
public import RemovableSingularityLean.OneSidedCurvature.MassFanCover

/-!
# Polar coordinates for low-height cell area

§4. Remove final minimizing parameters and the angular
seam using the coverage result from the unweighted estimate. This
argument does not need any lower curvature bound at the center.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


theorem tube_ray_fan
    {S U K C : Set E3} {rank : E3 → ℕ} {a t R η L : ℝ} {z : E3}
    {H f D : E3 → ℝ}
    (ht : 0 < t) (hR : 2 ≤ R) (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1)
    (ha : 2 * a = R * t) (hL : 0 ≤ L) (hshort : L * (R * t) ^ 2 ≤ 1 / 8)
    (hS : embedded_surface S) (hf : ContinuousOn f S)
    (hreg : ∀ y ∈ S, ContDiffAt ℝ 1 H y)
    (hb : ∀ y ∈ S, f y ∈ Icc (0 : ℝ) 1 ∧ ‖gapBaseGradient S H y‖ ≤ 2 * f y)
    (hD : Measurable (S.domRestrict D))
    (hp : proper_in S U) (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hC : C.Finite) (hz : z ∈ C) (hsub : ∀ b ∈ C, massCell S C rank a b ⊆ S ∩ K)
    (hM : MeasurableSet (massCell S C rank a z))
    {P : Q → E3} {A : Set Q} {j : Q → ℝ} {v : ℝ → E3} :
    let M := massCell S C rank a z
    let δ := intrinsicEDist S
    IsSigmaCompact A → InjOn v (Prod.snd '' A) →
    (∀ q ∈ A, q.2 ∈ Ioc (-Real.pi) Real.pi) →
    (∀ r ∈ Ioo 0 (2 * a), DifferentiableAt ℝ P (r,Real.pi)) →
    (∀ T ∈ Ioo 0 (2 * a), ∀ γ : ℝ → E3, γ 0 = z → MapsTo γ (Icc 0 T) M →
      LipschitzOnWith 1 γ (Icc 0 T) → δ z (γ T) = E T →
      IsLocallyUnitGeodesic S γ T → ∃ θ, ((T,θ) ∈ A ∨ θ = Real.pi) ∧ γ T = P (T,θ)) →
    (∀ q ∈ A, let γ := fun r => P (r,q.2)
      let b := fun r => j (r,q.2)
      0 < q.1 ∧ q.1 ≤ 2 * a ∧ (∀ r ∈ Ioc 0 q.1, (r,q.2) ∈ A) ∧
      γ 0 = z ∧ HasDerivAt γ (v q.2) 0 ∧
      ∃ d k : ℝ → ℝ, b 0 = 0 ∧ d 0 = 1 ∧ ContinuousOn k (Icc 0 q.1) ∧
        ∀ u ∈ Icc 0 q.1, HasDerivAt b (d u) u ∧ HasDerivAt d (-k u * b u) u ∧
          k u ≤ L ∧ -k u ≤ 2 * D (γ u) ^ 2 + L ∧ ContDiffAt ℝ 1 γ u ∧
          (∀ᶠ r in 𝓝 u, γ r ∈ S) ∧ ‖deriv γ u‖ = 1) →
    (∀ q ∈ A, let T := fderiv ℝ P q
      ContDiffAt ℝ 1 P q ∧ ⟪T (1,0), T (1,0)⟫ = 1 ∧ ⟪T (1,0), T (0,1)⟫ = 0 ∧
        ⟪T (0,1), T (0,1)⟫ = j q ^ 2) →
    (∫⁻ y in M, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
      E ((R * t) ^ 2) * (E svAreaFactor * E (8 * Real.pi) +
        E ((4 + 1024 * Real.exp 1) * (1 + Real.log R)) *
          ∫⁻ y in M, tubeRayEnergy H f D t η y ∂μ) := by
  intro M δ hA hin hangle hseam hgeo hray hg
  let J := massMinParams S z P A
  have hd (q) (h : q ∈ A) := (hg q h).1.differentiableAt one_ne_zero
  have hspeed (q) (h : q ∈ A) :
      MapsTo (fun r => P (r,q.2)) (Icc 0 q.1) S ∧
      LipschitzOnWith 1 (fun r => P (r,q.2)) (Icc 0 q.1) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hjac⟩ := hray q h
    exact mass_fan_speed fun r hr => (hjac r hr).2.2.2.2
  have hm : MapsTo P A S := fun q h =>
    (hspeed q h).1 (right_mem_Icc.mpr (hray q h).1.le)
  have hJ : IsSigmaCompact J := mass_params_sigma hS hA hm
    (fun q h => (hd q h).continuousAt.continuousWithinAt)
  have hi : InjOn P (massBeforeCut J) := by
    refine mass_injective_before_cut (D := J) (P := P) (z := z) hS hp ho ?_ (hin.mono (image_mono (fun _ h => h.1)))
      (fun q h => (hray q h.1).2.2.2.2.1)
    exact fun q h => ⟨(hray q h.1).1,(hray q h.1).2.2.2.1,
      (hspeed q h.1).1,(hspeed q h.1).2,h.2⟩
  have hcov := mass_fan_coverage hS hp ho hk hku hC hz hsub hA hm hd hseam hgeo
  refine tube_ray_cell (j := j) ht hR hη hsmall hL hshort hS hf hreg hb hD
    (fun _ hx => hx.1) hM hcov (mass_before_cut hJ).1 hi ?_
    (fun q hq => hg q hq.1.1)
  rintro ⟨r,θ⟩ hq γ b
  obtain ⟨hr,hr',_,_,_,hjac⟩ := hray _ hq.1.1
  refine ⟨⟨hr,hr'.trans_eq ha⟩,hangle _ hq.1.1,?_,hjac⟩
  have hseg (R) (h : (R,θ) ∈ J) := mass_params_section h
    (hray _ h.1).2.2.1 (hray _ h.1).2.2.2.1 (hspeed _ h.1).1 (hspeed _ h.1).2
  intro hy u hu
  obtain ⟨T,hrT,hT⟩ := hq.2
  obtain ⟨hus,_,he⟩ := (hseg r hq.1).2 u (Ioc_subset_Icc_self hu)
  exact ⟨(hseg T hT).1 u ⟨hu.1,hu.2.trans_lt hrT⟩,massCell_intermediate hy hus he⟩


end RemovableSingularityLean.OneSidedCurvature
