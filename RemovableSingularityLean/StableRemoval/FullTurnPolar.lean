/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnRay
public import RemovableSingularityLean.OneSidedCurvature.MassPolar
public import RemovableSingularityLean.Weights.InitialRadius
import RemovableSingularityLean.OneSidedCurvature.MassFanCover
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Tactic.Positivity

/-!
# Integrate the quadratic ray estimate over the minimizing parameters

§7. Work in each nearest-center cell and use the exact
variable cap r/100 along every ray, in the unscaled metric. The
constant is chosen before the free parameter in the mixed term.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff

local notation "P₀" => ball (0 : E3) 1 \ {(0 : E3)}

/-- The length d₀ before division by the distance to the puncture. -/
@[expose] noncomputable def fullTurnRadius (S : Set E3) (x : E3) : ℝ :=
  cappedRadius S (‖x‖/100) x

/-- Polar cost in surface area units. -/
@[expose] noncomputable def fullTurnAreaCost (S : Set E3) (ε : ℝ) (w : E3 → ℝ) (x : E3) : ℝ :=
  fullTurnRayCost ε (gapBaseCurvature S x) (fullTurnRadius S x)
    (w x) ‖gapBaseGradient S w x‖

theorem full_turn_radius_continuous {S : Set E3} (hs : embedded_surface S)
    (hp : proper_in S P₀) : ContinuousOn (fullTurnRadius S) S := by
  refine ((initial_radius_continuous hs hp).mul continuous_norm.continuousOn).congr ?_
  intro x hx
  exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hp.1 hx).2)).symm

theorem full_turn_radius_pos {S : Set E3} {x : E3} (hs : embedded_surface S)
    (hp : proper_in S P₀) (hx : x ∈ S) : 0 < fullTurnRadius S x :=
  cappedRadius_pos hs (div_pos (norm_pos_iff.mpr (hp.1 hx).2) (by norm_num)) hx

private theorem full_turn_radius_along {S : Set E3} {z : E3} {R : ℝ} {γ : ℝ → E3}
    (hs : embedded_surface S) (hp : proper_in S P₀)
    (hq : 0 < gapBaseCurvature S z) (he : z = γ 0)
    (hm : MapsTo γ (Icc 0 R) S) (hl : LipschitzOnWith 1 γ (Icc 0 R))
    (hseg : intrinsicEDist S (γ 0) (γ R) = ENNReal.ofReal R)
    (hc : ContinuousOn γ (Icc 0 R)) (hr : 0 ≤ R) :
    let d := fullTurnRadius S ∘ γ
    let κ := gapBaseCurvature S ∘ γ
    ContinuousOn d (Icc 0 R) ∧ (∀ t ∈ Icc 0 R, 0 < d t ∧ 0 ≤ κ t ∧ κ t*d t ≤ 1) ∧
      (∀ t ∈ Icc 0 R, ∀ u ∈ Icc 0 t, d t ≤ t-u + d u) ∧
      d 0 ≤ 1 / gapBaseCurvature S z := by
  intro d κ
  refine ⟨(full_turn_radius_continuous hs hp).comp hc hm,?_,?_,?_⟩
  · intro t ht
    have hpos := full_turn_radius_pos hs hp (hm ht)
    have h := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (gapBaseCurvature_nonneg S (γ t)))).mp (cappedRadius_le_reciprocal (hm ht) (‖γ t‖/100))
    refine ⟨hpos,gapBaseCurvature_nonneg _ _,?_⟩
    change gapBaseCurvature S (γ t)*fullTurnRadius S (γ t) ≤ 1
    unfold fullTurnRadius at *
    linarith only [h,hpos]
  · intro t ht u hu
    have hu' := Icc_subset_Icc_right ht.2 hu
    have h := (initial_radius_lipschitz hp (hm ht) (hm hu')).trans
      ((intrinsicEDist_comm S (γ t) (γ u)).le.trans
        (intrinsicEDist_interval_eq hm hl hseg hu.1 hu.2 ht.2).le)
    rw [edist_dist,Real.dist_eq,ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hu.2)] at h
    exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) h)
  rw [he] at hq ⊢
  exact (cappedRadius_le_reciprocal (hm (left_mem_Icc.mpr hr)) _).trans
    (one_div_le_one_div_of_le hq (le_add_of_nonneg_left zero_le_one))

private theorem full_turn_radial {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/8) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (T : ℝ) (I : Set ℝ) (j w : ℝ → ℝ) (G : ℝ → ℝ≥0∞),
      0 < T → (∀ r ∈ I, ∃ (R Q C : ℝ) (K d κ g ρ : ℝ → ℝ), r ∈ Ioc 0 R ∧ Ioc 0 R ⊆ I ∧
      j 0 = 0 ∧ d 0 = 1 ∧
      (∀ u ∈ Icc 0 R, HasDerivAt j (d u) u) ∧
      (∀ u ∈ Icc 0 R, HasDerivAt d (-K u * j u) u) ∧
      ContinuousOn K (Icc 0 R) ∧ ContinuousOn κ (Icc 0 R) ∧
      0 ≤ C ∧ (∀ u ∈ Icc 0 R, K u ≤ C) ∧
      (∀ u ∈ Icc 0 R, |K u| ≤ κ u ^ 2) ∧
      C * R ^ 2 ≤ 1 / 8 ∧ R ≤ T ∧ 0 < Q ∧ 1 ≤ Q * T ∧ c / Q ≤ R ∧
      (∀ u ∈ Icc 0 (c / Q), Q / 2 ≤ κ u ∧ κ u ≤ 2 * Q) ∧
      ContinuousOn ρ (Icc 0 R) ∧ (∀ u ∈ Icc 0 R, 0 < ρ u ∧ 0 ≤ κ u ∧ κ u * ρ u ≤ 1) ∧
      (∀ u ∈ Icc 0 R, ∀ v ∈ Icc 0 u, ρ u ≤ u-v + ρ v) ∧ ρ 0 ≤ 1/Q ∧
      ContinuousOn g (Icc 0 R) ∧ (∀ u ∈ Icc 0 R, HasDerivAt w (g u) u) ∧
      ∀ u ∈ Ioc 0 R, ENNReal.ofReal (fullTurnRayCost ε (κ u) (ρ u) (w u) (g u)) ≤ G u) →
      (∫⁻ u in I, ENNReal.ofReal (w u ^ 2) * ENNReal.ofReal (j u)) ≤
        ENNReal.ofReal (D * T ^ 2) * ∫⁻ u in I, G u * ENNReal.ofReal (j u) := by
  let D := fullTurnRayFactor c
  have hD : 0 < D := by unfold D fullTurnRayFactor; positivity
  refine ⟨D,hD,?_⟩
  intro ε hε T I j w G ht h
  let E := ∫⁻ u in I, G u * ENNReal.ofReal (j u)
  have hsub : I ⊆ Ioc 0 T := by
    intro r hr
    obtain ⟨R,_,_,_,_,_,_,_,hr',_,_,_,_,_,_,_,_,_,_,_,hT,_⟩ := h r hr
    exact ⟨hr'.1,hr'.2.trans hT⟩
  have hb (r) (hr : r ∈ I) : ENNReal.ofReal (w r ^ 2) * ENNReal.ofReal (j r) ≤
      ENNReal.ofReal (D * T) * E := by
    obtain ⟨R,Q,C,K,d,κ,g,ρ,hr',hi,hj,hd,hj',hd',hk,hκ,hC,hK,hgauss,hshort,hT,hq,hqt,
      hcore,hbase,hρ,hρ',hlip,hinit,hg,hw,hG⟩ := h r hr
    let f := fun u => fullTurnRayCost ε (κ u) (ρ u) (w u) (g u)
    have hcj : ContinuousOn j (Icc 0 R) := fun u hu => (hj' u hu).continuousAt.continuousWithinAt
    have hcw : ContinuousOn w (Icc 0 R) := fun u hu => (hw u hu).continuousAt.continuousWithinAt
    have hf : ContinuousOn f (Icc 0 R) :=
      (((hκ.pow 2).mul (hcw.pow 2)).add
        (continuousOn_const.mul ((hcw.div hρ (fun u hu => (hρ' u hu).1.ne')).pow 2))).add
        (continuousOn_const.mul (hg.pow 2))
    have hf₀ (u) (_ : u ∈ Ioc 0 R) : 0 ≤ f u := full_turn_cost_nonneg hε _ _ _ _
    have hj₀ (u) (hu : u ∈ Ioc 0 R) : 0 ≤ j u :=
      (div_nonneg hu.1.le zero_le_two).trans
        (mass_jacobi_lower hj hd hj' hd' hC hK hshort u (Ioc_subset_Icc_self hu))
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] fun u => f u * j u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (hf₀ u hu) (hj₀ u hu)
    have hfi : IntegrableOn (fun u => f u * j u) (Ioc 0 R) :=
      (hf.mul hcj).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal (full_turn_ray hc hc' hε ht hj hd hj' hd' hk hκ hC hK
      hgauss hshort hT hq hqt hcore hbase hρ hρ' hlip hinit hg hw r hr')).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * T)]
    refine mul_le_mul_right ?_ _
    change ENNReal.ofReal (∫ u in Ioc 0 R, f u * j u) ≤ E
    rw [ofReal_integral_eq_lintegral_ofReal hfi hnn]
    refine le_trans ?_ (lintegral_mono_set (f := fun u => G u * ENNReal.ofReal (j u)) hi)
    refine setLIntegral_mono' measurableSet_Ioc ?_
    intro u hu
    rw [ENNReal.ofReal_mul (hf₀ u hu)]
    exact mul_le_mul_left (hG u hu) _
  refine (setLIntegral_mono measurable_const hb).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
  rw [Real.volume_Ioc,sub_zero,mul_right_comm,← ENNReal.ofReal_mul (by positivity :
    0 ≤ D * T),mul_assoc,← pow_two]


theorem full_turn_polar {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {S C : Set E3} {rank : E3 → ℕ} {t H : ℝ} {z : E3}
      {w : E3 → ℝ} {P : ℝ × ℝ → E3} {J : Set (ℝ × ℝ)} {j : ℝ × ℝ → ℝ},
      let κ := gapBaseCurvature S
      let δ := intrinsicEDist S
      let M := massCell S C rank t z
      let D := J ∩ P ⁻¹' M
      let W := fun q => ENNReal.ofReal (w (P q) ^ 2) * ENNReal.ofReal (j q)
      let G := fun q => ENNReal.ofReal (fullTurnAreaCost S ε w (P q)) * ENNReal.ofReal (j q)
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
      MeasurableSet D → AEMeasurable W (volume.restrict D) → AEMeasurable G (volume.restrict D) →
      (∫⁻ q in D, W q) ≤ ENNReal.ofReal (B * t ^ 2) * ∫⁻ q in D, G q := by
  obtain ⟨A,hA,hint⟩ := full_turn_radial hc hc'
  refine ⟨A * 2 ^ 2,by positivity,?_⟩
  intro ε S C rank t H z w P J j κ δ M D W G hS hp hε ht hH hshort hq hcore hmin hw hdata hD hW hG
  rw [mul_assoc,← mul_pow]
  refine mass_angle_fubini hD hW hG ?_
  intro θ
  let γ := fun r => P (r, θ)
  let I := {r | (r, θ) ∈ J}
  let a := fun r => j (r, θ)
  refine hint hε (2 * t) (I ∩ γ ⁻¹' M) a (w ∘ γ) (fun u => ENNReal.ofReal (fullTurnAreaCost S ε w (γ u))) (by positivity) ?_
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
  have hR₀ := hr'.1.trans_le hr'.2
  obtain ⟨hsγ,hlγ⟩ := mass_fan_speed (S := S) (γ := γ) (fun u hu => (h u hu).2.2.2.2)
  have he (u) (hu : u ∈ Icc 0 R) : intrinsicEDist S z (γ u) = ENNReal.ofReal u :=
    ((hray R hR).2.2 u hu).2.1
  have he₀ : z = γ 0 := by
    apply edist_eq_zero.mp
    apply le_bot_iff.mp
    change edist z (γ 0) ≤ 0
    simpa only [he 0 (left_mem_Icc.mpr hR₀.le),ENNReal.ofReal_zero] using
      edist_le_intrinsicEDist S z (γ 0)
  have heR : intrinsicEDist S (γ 0) (γ R) = ENNReal.ofReal R :=
    he₀ ▸ he R (right_mem_Icc.mpr hR₀.le)
  obtain ⟨hrc,hrg,hrl,hri⟩ := full_turn_radius_along hS hp hq₀ he₀ hsγ hlγ heR hγ hR₀.le
  refine ⟨R,κ z,H,K,d,κ ∘ γ,deriv (w ∘ γ),fullTurnRadius S ∘ γ,hr',hsub,hj,hd,
    fun u hu => (h u hu).1,fun u hu => (h u hu).2.1,hk,hκ,hH,fun u hu => (h u hu).2.2.1,
    fun u hu => (h u hu).2.2.2.1,?_,hRT,hq₀,((div_lt_iff₀ ht').mp hq).le,
    hcR,hbase,hrc,hrg,hrl,hri,fun u hu => (htest u hu).1.continuousWithinAt,
    fun u hu => (htest u hu).2.1,?_⟩
  · exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR₀.le ht'.le).mpr hRT) hH).trans hshort
  intro u hu
  have hg := pow_le_pow_left₀ (abs_nonneg _) (htest u (Ioc_subset_Icc_self hu)).2.2 2
  rw [sq_abs] at hg
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hε.le)))

end RemovableSingularityLean.StableRemoval
