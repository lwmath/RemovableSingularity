/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnPolar
public import RemovableSingularityLean.OneSidedCurvature.MassFlowBound
import RemovableSingularityLean.OneSidedCurvature.MassMeasurable
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Quadratic estimate on the actual nearest-center cells

§7. Use the minimizing domain and area formula of the
earlier small-radius argument, with the quadratic ray estimate here.
Every constant is fixed before the choice of the test or its energy.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff RealInnerProductSpace Real

local notation "P₀" => ball (0 : E3) 1 \ {(0 : E3)}
local notation "Q" => ℝ × ℝ

theorem full_turn_area_continuous {S M : Set E3} {w : E3 → ℝ} {ε : ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hms : M ⊆ S)
    (hw : ∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) :
    ContinuousOn (fullTurnAreaCost S ε w) M := by
  have hf : ContinuousOn w M := fun y hy => (hw y hy).continuousWithinAt.mono hms
  have hg := mass_gradient_continuous hs hms hw
  have hk := (continuousOn_gapBaseCurvature hs).mono hms
  have hd := (full_turn_radius_continuous hs hp).mono hms
  exact (((hk.pow 2).mul (hf.pow 2)).add
    (continuousOn_const.mul ((hf.div hd (fun _ hx => (full_turn_radius_pos hs hp (hms hx)).ne')).pow 2))).add
    (continuousOn_const.mul (hg.pow 2))

theorem full_turn_cell_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {S C : Set E3} {rank : E3 → ℕ} {t H : ℝ} {z : E3}
      {w : E3 → ℝ} {P : ℝ × ℝ → E3} {J : Set (ℝ × ℝ)} {j : ℝ × ℝ → ℝ},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      embedded_surface S → proper_in S P₀ → 0 < ε → 0 < t → 0 ≤ H → H * (2 * t) ^ 2 ≤ 1 / 8 →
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
      MeasurableSet M → surfaceMeasure E3 (M \ P '' J) = 0 →
      IsSigmaCompact J → InjOn P J → (∀ q ∈ J, ContDiffAt ℝ 1 P q) →
      (∀ q ∈ J, let L := fderiv ℝ P q
        q.1 ≤ 2 * t ∧ ⟪L (1,0), L (1,0)⟫ = 1 ∧ ⟪L (1,0), L (0,1)⟫ = 0 ∧
          ⟪L (0,1), L (0,1)⟫ = j q ^ 2) →
      (∫⁻ y in M, ENNReal.ofReal (w y ^ 2) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (B * t ^ 2) * ∫⁻ y in M, ENNReal.ofReal (fullTurnAreaCost S ε w y) ∂surfaceMeasure E3 := by
  obtain ⟨B,hB,hest⟩ := full_turn_polar hc hc'
  refine ⟨B,hB,?_⟩
  intro ε S C rank t H z w P J j κ δ M hS hp hε ht hH hshort hq hcore hmin hw hdata
    hM hcov ho hin hP hg
  have hj (q) (hq : q ∈ J) : 0 < j q := by
    obtain ⟨r,θ⟩ := q
    obtain ⟨_,hray,hjac⟩ := hdata θ ⟨r,hq⟩
    obtain ⟨d,K,hzero,hone,_,hd⟩ := hjac r hq
    have hr := (hray r hq).1
    have hh := (sq_le_sq₀ hr.le (mul_pos zero_lt_two ht).le).mpr (hg _ hq).1
    exact polar_jacobi_pos hzero hone (fun _ hu => (hd _ hu).1) (fun _ hu => (hd _ hu).2.1)
      hH (fun _ hu => (hd _ hu).2.2.1) ⟨hr,le_rfl⟩
      (((mul_le_mul_of_nonneg_left hh hH).trans hshort).trans_lt (by norm_num))
  have hjc : ContinuousOn j J := by
    have hu : ContinuousOn (fun q => ‖fderiv ℝ P q (0,1)‖) J :=
      fun q h => (((hP q h).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).norm.continuousWithinAt
    refine hu.congr fun q h => ?_
    have he := (hg q h).2.2.2
    rw [real_inner_self_eq_norm_sq] at he
    exact ((sq_eq_sq₀ (norm_nonneg _) (hj q h).le).mp he).symm
  have hJ : MeasurableSet J := by
    obtain ⟨K,hK,hKs⟩ := ho
    rw [← hKs]
    exact MeasurableSet.iUnion fun n => (hK n).measurableSet
  have hms : M ⊆ S := fun _ h => h.1
  have hcP : ContinuousOn P J := fun q h => (hP q h).continuousAt.continuousWithinAt
  have hD := (mass_polar_measurable hS hms hM hw zero_le_two hJ hcP hjc).1
  let D := J ∩ P ⁻¹' M
  have hcP' : ContinuousOn P D := hcP.mono inter_subset_left
  have hmap : MapsTo P D M := fun _ h => h.2
  have hj' := ((hjc.mono (show D ⊆ J from inter_subset_left)).aemeasurable
    (μ := volume) hD).ennreal_ofReal
  have hcw : ContinuousOn w M := fun y hy => (hw y hy).continuousWithinAt.mono hms
  have hw' : ContinuousOn (fun q => w (P q)^2) D := (hcw.comp hcP' hmap).pow 2
  have hge := (full_turn_area_continuous (ε := ε) hS hp hms hw).comp hcP' hmap
  have hW := (hw'.aemeasurable hD).ennreal_ofReal.mul hj'
  have hG := (hge.aemeasurable hD).ennreal_ofReal.mul hj'
  have he := mass_area_cell hM hcov ho hin hP hj (fun q h => (hg q h).2) hD
  rw [he,he,mul_left_comm]
  exact mul_le_mul_right (hest hS hp hε ht hH hshort hq hcore hmin hw hdata hD hW hG) _

theorem full_turn_fan_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {S K C : Set E3} {rank : E3 → ℕ} {t H a : ℝ} {z : E3}
      {w : E3 → ℝ} {P : Q → E3} {A : Set Q} {j : Q → ℝ} {v : ℝ → E3},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      embedded_surface S → proper_in S P₀ → 0 < ε → IsCompact K → K ⊆ P₀ →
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
      (∫⁻ y in M, ENNReal.ofReal (w y ^ 2) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (B * t ^ 2) * ∫⁻ y in M, ENNReal.ofReal (fullTurnAreaCost S ε w y) ∂surfaceMeasure E3 := by
  obtain ⟨B,hB,hest⟩ := full_turn_cell_bound hc hc'
  refine ⟨B,hB,?_⟩
  intro ε S K C rank t H a z w P A j v κ δ M hS hp hε hk hku hC hz hsub
    ht hH hshort hM hq hcore hmin hw hA hin hseam hgeo hreach hray hg
  have ho : IsOpen P₀ := isOpen_ball.sdiff isClosed_singleton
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
  refine hest (j := j) hS hp hε ht hH hshort hq hcore hmin hw ?_ hM hcov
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

theorem full_turn_flow_bound {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 8192) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {S K C : Set E3} {rank : E3 → ℕ} {t H : ℝ} {z : E3}
      {w : E3 → ℝ},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      embedded_surface S → proper_in S P₀ → 0 < ε → IsCompact K → K ⊆ P₀ →
      C.Finite → z ∈ C → z ∈ S → (∀ b ∈ C, massCell S C rank t b ⊆ S ∩ K) →
      0 < t → t < 1 / 8 → 0 ≤ H → H * (2 * t) ^ 2 ≤ 1 / 8 →
      (∀ y ∈ S ∩ K, massGauss S y ≤ H ∧ |massGauss S y| ≤ κ y ^ 2) →
      MeasurableSet M → 1 / (2 * t) < κ z →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (1 / (8 * κ z)) → y ∈ M ∧ κ y ≤ 2 * κ z) →
      (∀ y ∈ S, δ z y ≤ ENNReal.ofReal (c / κ z) → κ z / 2 ≤ κ y) →
      (∀ y ∈ M, ContDiffWithinAt ℝ 1 w S y) →
      (∫⁻ y in M, ENNReal.ofReal (w y ^ 2) ∂surfaceMeasure E3) ≤
        ENNReal.ofReal (B * t ^ 2) * ∫⁻ y in M, ENNReal.ofReal (fullTurnAreaCost S ε w y) ∂surfaceMeasure E3 := by
  obtain ⟨B,hB,hest⟩ := full_turn_fan_bound hc (hc'.trans (by norm_num))
  refine ⟨B,hB,?_⟩
  intro ε S K C rank t H z w κ δ M hS hp hε hk hku hC hz hzs hsub
    ht ht' hH hshort hcurv hM hq hcore hmin hw
  have ho : IsOpen P₀ := isOpen_ball.sdiff isClosed_singleton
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
  refine hest (P := P) (v := rayDirection a b) (j := j) (a := π) hS hp hε hk hku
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

end RemovableSingularityLean.StableRemoval
