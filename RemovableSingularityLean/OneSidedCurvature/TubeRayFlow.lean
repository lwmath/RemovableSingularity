/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.TubeRayFan
public import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Low endpoints of the geodesic flow on the actual cell

§4. Apply the low-height ray estimate to the geodesic
flow on the full angular strip. Only the cells need curvature
bounds. No assumption on the curvature scale of the center enters.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory


open Filter Topology LocalGeometry
open scoped ENNReal ContDiff RealInnerProductSpace
local notation "E" => ENNReal.ofReal
local notation "Q" => ℝ × ℝ
local notation "μ" => surfaceMeasure E3


open scoped Real

theorem tube_ray_flow
    {S U K C : Set E3} {rank : E3 → ℕ} {ρ t R η L : ℝ} {z : E3}
    {H f D : E3 → ℝ}
    (ht : 0 < t) (hR : 2 ≤ R) (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : η * Real.log R ≤ 1)
    (ha₀ : 2 * ρ = R * t) (hL : 0 ≤ L) (hshort : L * (R * t) ^ 2 ≤ 1 / 8)
    (hS : embedded_surface S) (hf : ContinuousOn f S)
    (hreg : ∀ y ∈ S, ContDiffAt ℝ 1 H y)
    (hb₀ : ∀ y ∈ S, f y ∈ Icc (0 : ℝ) 1 ∧ ‖gapBaseGradient S H y‖ ≤ 2 * f y)
    (hD : Measurable (S.domRestrict D))
    (hp : proper_in S U) (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hC : C.Finite) (hz : z ∈ C) (hsub : ∀ b ∈ C, massCell S C rank ρ b ⊆ S ∩ K)
    (hM : MeasurableSet (massCell S C rank ρ z))
    (hzs : z ∈ S)
    (hcurv : ∀ y ∈ S ∩ K, massGauss S y ≤ L ∧ -massGauss S y ≤ 2 * D y ^ 2 + L) :
    let M := massCell S C rank ρ z
    (∫⁻ y in M, if H y < 2 * t then (1 : ℝ≥0∞) else 0 ∂μ) ≤
      E ((R * t) ^ 2) * (E svAreaFactor * E (8 * Real.pi) +
        E ((4 + 1024 * Real.exp 1) * (1 + Real.log R)) *
          ∫⁻ y in M, tubeRayEnergy H f D t η y ∂μ) := by
  intro M
  have hapos : 0 < ρ := by nlinarith only [ha₀,mul_pos ht (by linarith : 0 < R)]
  obtain ⟨a,b,d,F,hd,ha,hb,hab,hF,h0,_,hin,hmatch⟩ :=
    mass_cell_fan hS hp ho hk hku hC hz hzs hsub hapos
  let P := fun q => (F q).1
  let A := Ioo 0 (2*ρ) ×ˢ Ioo (-π) π
  have ha' : IsOpen A := isOpen_Ioo.prod isOpen_Ioo
  let : LocallyCompactSpace A := ha'.locallyCompactSpace
  have hA : IsSigmaCompact A := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hpos : Ico 0 (2*ρ) ⊆ Ioo (-d) (2*ρ) := fun _ h =>
    ⟨(neg_lt_zero.mpr hd).trans_le h.1, h.2⟩
  have ht₂ : 0 < 2 * ρ := by positivity
  obtain ⟨j,D₁,hj⟩ := hF.jacobi hd ht₂ hS hp ho h0 ha hb hab
  refine tube_ray_fan (P := P) (v := rayDirection a b) (j := j) ht hR hη hsmall
    ha₀ hL hshort hS hf hreg hb₀ hD hp ho hk hku hC hz hsub hM hA (hin.mono ?_)
    (fun q hq => Ioo_subset_Ioc_self hq.2) ?_ ?_ ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩
    exact Ioo_subset_Ioc_self hq.2
  · intro r hr
    exact (hF.position (hpos (Ioo_subset_Ico_self hr)) π).1.differentiableAt one_ne_zero
  · intro T hT γ hg hm hl he _
    exact mass_flow_seam hT he (hmatch T hT γ hg hm hl he) (fun _ hr _ hθ _ => ⟨hr,hθ⟩)
  · rintro ⟨r,θ⟩ ⟨hr,hθ⟩ γ b'
    have hseg : Icc 0 r ⊆ Ico 0 (2*ρ) := fun _ h => ⟨h.1,h.2.trans_lt hr.2⟩
    obtain ⟨hj₀,hD,hk',hjac⟩ := hj θ
    have hg : γ 0 = z := congrArg Prod.fst (h0 θ)
    refine ⟨hr.1, hr.2.le, fun _ hu => ⟨⟨hu.1,hu.2.trans_lt hr.2⟩,hθ⟩,hg,?_,
      fun u => D₁ (u,θ),fun u => massGauss S (P (u,θ)),hj₀,hD,hk'.mono hseg,?_⟩
    · exact (hF.position (hpos ⟨le_rfl,ht₂⟩) θ).2.2.2.1.congr_deriv
        (congrArg Prod.snd (h0 θ))
    intro u hu
    have hpu := hpos (hseg hu)
    obtain ⟨_,hγ,hm,_,hspeed,_⟩ := hF.position hpu θ
    have hdist := mass_unit_distance (γ := γ) (V := fun s => (F (s,θ)).2) hu.1
      (fun s h => (hF s (hpos (hseg (Icc_subset_Icc_right hu.2 h))) θ).1)
    rw [hg] at hdist
    have hlt : intrinsicEDist S (γ u) z < ENNReal.ofReal (2*ρ) := by
      rw [intrinsicEDist_comm]
      exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ht₂).mpr (hseg hu).2)
    obtain ⟨w, hw', hmem⟩ := massCell_cover hC (show γ u ∈ S from hm.self_of_nhds) hz hlt rank
    have hga := hcurv _ (hsub w hw' hmem)
    exact ⟨(hjac u (hseg hu)).1,(hjac u (hseg hu)).2.1,hga.1,hga.2,hγ,hm,hspeed⟩
  · rintro ⟨r,θ⟩ ⟨hr,_⟩
    have h := Ioo_subset_Ico_self hr
    exact ⟨(hF.position (hpos h) θ).1, ((hj θ).2.2.2 r h).2.2⟩

end RemovableSingularityLean.OneSidedCurvature
