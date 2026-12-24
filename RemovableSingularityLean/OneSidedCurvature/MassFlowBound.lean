/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.MassFlowJacobi
public import RemovableSingularityLean.OneSidedCurvature.MassFanReach
public import RemovableSingularityLean.OneSidedCurvature.MassFanBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The weighted estimate on the actual nearest-center cell

§4. Apply the area bound with the joint geodesic flow
on the full angular strip. All rays here have a common minimizing core
and the curvature control is only needed on the union of cells.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set Metric Filter Topology LocalGeometry
open scoped ENNReal RealInnerProductSpace ContDiff

open MeasureTheory
open scoped Real

theorem mass_flow_bound (s c : ℝ) (hs : 2 < s) (hc : 0 < c) (hc' : c ≤ 1 / 8192) :
    ∃ B : ℝ, 0 < B ∧ ∀ {S U K C : Set E3} {rank : E3 → ℕ} {t H : ℝ} {z : E3}
      {w : E3 → ℝ},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      embedded_surface S → proper_in S U → IsOpen U → IsCompact K → K ⊆ U →
      C.Finite → z ∈ C → z ∈ S → (∀ b ∈ C, massCell S C rank t b ⊆ S ∩ K) →
      0 < t → t < 1 / 8 → 0 ≤ H → H * (2 * t) ^ 2 ≤ 1 / 8 →
      (∀ y ∈ S ∩ K, massGauss S y ≤ H ∧ |massGauss S y| ≤ κ y ^ 2) →
      MeasurableSet M → 1 / (2 * t) < κ z →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) → y ∈ M ∧ κ y ≤ 2 * κ z) →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) → κ z / 2 ≤ κ y) →
      (∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) →
      (∫⁻ y in M, ENNReal.ofReal (|w y| ^ s) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (B * t ^ s) * ∫⁻ y in M, massEnergy S s w y ∂surfaceMeasure E3 := by
  obtain ⟨B,hB,hest⟩ := mass_fan_bound s c hs hc (hc'.trans (by norm_num))
  refine ⟨B,hB,?_⟩
  intro S U K C rank t H z w κ δ M hS hp ho hk hku hC hz hzs hsub
    ht ht' hH hshort hcurv hM hq hcore hmin hw
  obtain ⟨a,b,d,F,hd,ha,hb,hab,hF,h0,_,hin,hmatch⟩ :=
    mass_cell_fan hS hp ho hk hku hC hz hzs hsub ht
  let P := fun q => (F q).1
  let A := Ioo 0 (2*t) ×ˢ Ioo (-π) π
  have ha' : IsOpen A := isOpen_Ioo.prod isOpen_Ioo
  let : LocallyCompactSpace A := ha'.locallyCompactSpace
  have hA : IsSigmaCompact A := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have hpos : Ico 0 (2*t) ⊆ Ioo (-d) (2*t) := fun _ h =>
    ⟨(neg_lt_zero.mpr hd).trans_le h.1, h.2⟩
  have ht₂ : 0 < 2 * t := by positivity
  obtain ⟨j,D,hj⟩ := hF.jacobi hd ht₂ hS hp ho h0 ha hb hab
  refine hest (P := P) (v := rayDirection a b) (j := j) (a := π) hS hp ho hk hku
    hC hz hsub ht hH hshort hM hq hcore hmin hw hA (hin.mono ?_) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩
    exact Ioo_subset_Ioc_self hq.2
  · intro r hr
    exact (hF.position (hpos (Ioo_subset_Ico_self hr)) π).1.differentiableAt one_ne_zero
  · intro T hT γ hg hm hl he _
    exact mass_flow_seam hT he (hmatch T hT γ hg hm hl he) (fun _ hr _ hθ _ => ⟨hr,hθ⟩)
  · refine mass_fan_reach (A := A) hS hzs (hp.isCompact_inter hk hku) inter_subset_left ht
      ht' hq (fun y hy hy' => ⟨hsub z hz (hcore y hy hy').1, (hcore y hy hy').2⟩)
      hc' hd hF (fun θ => congrArg Prod.fst (h0 θ)) ?_
    rintro θ ⟨q,hq',rfl⟩ R hR _
    exact ⟨hR,hq'.2⟩
  · rintro ⟨r,θ⟩ ⟨hr,hθ⟩ γ b'
    have hseg : Icc 0 r ⊆ Ico 0 (2*t) := fun _ h => ⟨h.1,h.2.trans_lt hr.2⟩
    obtain ⟨hj₀,hD,hk',hjac⟩ := hj θ
    have hg : γ 0 = z := congrArg Prod.fst (h0 θ)
    refine ⟨hr.1, hr.2.le, fun _ hu => ⟨⟨hu.1,hu.2.trans_lt hr.2⟩,hθ⟩,hg,?_,
      fun u => D (u,θ),fun u => massGauss S (P (u,θ)),hj₀,hD,hk'.mono hseg,?_⟩
    · exact (hF.position (hpos ⟨le_rfl,ht₂⟩) θ).2.2.2.1.congr_deriv
        (congrArg Prod.snd (h0 θ))
    intro u hu
    have hpu := hpos (hseg hu)
    obtain ⟨_,hγ,hm,_,hspeed,_⟩ := hF.position hpu θ
    have hdist := mass_unit_distance (γ := γ) (V := fun s => (F (s,θ)).2) hu.1
      (fun s h => (hF s (hpos (hseg (Icc_subset_Icc_right hu.2 h))) θ).1)
    rw [hg] at hdist
    have hlt : intrinsicEDist S (γ u) z < ENNReal.ofReal (2*t) := by
      rw [intrinsicEDist_comm]
      exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ht₂).mpr (hseg hu).2)
    obtain ⟨w, hw', hmem⟩ := massCell_cover hC (show γ u ∈ S from hm.self_of_nhds) hz hlt rank
    have hga := hcurv _ (hsub w hw' hmem)
    exact ⟨(hjac u (hseg hu)).1,(hjac u (hseg hu)).2.1,hga.1,hga.2,hγ,hm,hspeed⟩
  · rintro ⟨r,θ⟩ ⟨hr,_⟩
    have h := Ioo_subset_Ico_self hr
    exact ⟨(hF.position (hpos h) θ).1, ((hj θ).2.2.2 r h).2.2⟩

end RemovableSingularityLean.OneSidedCurvature
