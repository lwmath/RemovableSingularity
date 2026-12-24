/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnWidth
public import RemovableSingularityLean.StableRemoval.FullTurnEndpointIntegral
import RemovableSingularityLean.IntrinsicFlux.FluxTurnCut
import RemovableSingularityLean.IntrinsicFlux.FluxSupport
import RemovableSingularityLean.OneSidedCurvature.MassDistances
import RemovableSingularityLean.OneSidedCurvature.TubeProductLip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RemovableSingularityLean.IntrinsicFlux.FluxCutProductAE
import RemovableSingularityLean.IntrinsicFlux.FluxPatchNorms
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import RemovableSingularityLean.RemovalCriteria.GrowthHard
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology

public section

/-!
# An actual test supported inside the return graph

§7. Use the intrinsic distance from good points with
nonzero test, divided by the current radius. The cutoff is constant
one near these points. The gradient cost is uniform in radial units.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology LocalGeometry OneSidedCurvature IntrinsicFlux RemovalCriteria
open scoped Real RealInnerProductSpace ContDiff ENNReal

local notation "E" => ENNReal.ofReal
local notation "D" => intrinsicEDist
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)} : Set E3)
local notation "T" => (2 * π)

variable {S k Y : Set E3} {N : E3 → E3} {Φ : ℝ → E3 → E3} {l b ε δ : ℝ}
    {f : E3 → ℝ} {x p : E3}

private theorem full_turn_cut_plateau (hs : embedded_surface S) (hp : proper_in S P₀)
    (hδ : 0 < δ) (hx : x ∈ S) (hx' : x ∈ Y) :
    let χ := fluxTurnCut S Y (fun p => ‖p‖) δ
    χ x = 1 ∧ gapBaseGradient S χ x = 0 := by
  intro χ
  let a := tubeCutDistance S Y 1
  have h₀ : a x = 0 := by
    have hu : (⨅ z : Y, D S z x) = 0 :=
      nonpos_iff_eq_zero.mp ((iInf_le _ (⟨x,hx'⟩ : Y)).trans_eq (intrinsicEDist_self hx))
    simp [a,tubeCutDistance,hu]
  have hlt : 8*a x < δ*‖x‖ := by
    rw [h₀,mul_zero]
    exact mul_pos hδ (norm_pos_iff.mpr (hp.1 hx).2)
  have h₁ : ContinuousWithinAt (fun z => 8*a z) S x :=
    continuousWithinAt_const.mul (tube_cut_distance_continuous hs x hx)
  have h₂ : ContinuousWithinAt (fun z => δ*‖z‖) S x :=
    continuousWithinAt_const.mul continuous_norm.continuousWithinAt
  have he : χ =ᶠ[𝓝[S] x] fun _ => 1 := by
    filter_upwards [h₁.eventually_lt h₂ hlt,mass_intrinsic_near hs hx zero_lt_one] with z hz hd
    unfold χ fluxTurnCut
    rw [ite_eq_left (show ∃ y ∈ Y, D S y z < ⊤ from ⟨x,hx',hd.trans ENNReal.ofReal_lt_top⟩)]
    have hb' : 0 < δ*‖z‖ := lt_of_le_of_lt (mul_nonneg (by norm_num)
      (show 0 ≤ a z from ENNReal.toReal_nonneg)) hz
    have h : 8*a z / (δ*‖z‖) < 1 := (div_lt_one hb').mpr hz
    exact (congrArg (max (0:ℝ)) (min_eq_left (by linarith only [h] :
      1 ≤ 2 - 8*a z / (δ*‖z‖)))).trans (max_eq_right zero_le_one)
  refine ⟨he.self_of_nhdsWithin hx,?_⟩
  simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hx,
    fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]

private theorem full_turn_cut_inside (hp : proper_in S P₀)
    (hδ : δ ∈ Ioc (0:ℝ) (1/8)) (hp' : p ∈ S)
    (h : tubeCutDistance S Y 1 p ≤ δ*‖p‖/4) :
    ∃ x ∈ Y, D S x p < E (δ*‖x‖) := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr (hp.1 hp').2
  have hpos := mul_pos hδ.1 hr
  have hcap := mul_le_mul_of_nonneg_right hδ.2 hr.le
  have h₁ : tubeCutDistance S Y 1 p < δ*‖p‖/2 := by linarith only [h,hpos]
  have h₂ : δ*‖p‖/2 ≤ 1 := by linarith only [hcap,mem_ball_zero_iff.mp (hp.1 hp').1]
  obtain ⟨x,hx,hd⟩ := ((tube_cut_distance zero_le_one).2.2 h₂ p).mp h₁
  have h₃ := (edist_le_intrinsicEDist _ _ _).trans_lt hd
  rw [edist_dist,dist_eq_norm,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at h₃
  have h₄ : ‖p‖/2 < ‖x‖ := by
    linarith only [(abs_le.mp (abs_norm_sub_norm_le x p)).1,h₃,hcap,hr]
  refine ⟨x,hx,hd.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₄.le hδ.1.le

private theorem full_turn_cut_support {A : Set E3} (hs : embedded_surface S) (hp : proper_in S P₀)
    (hδ : δ ∈ Ioc (0:ℝ) (1/8)) (hc : HasCompactSupport (S.domRestrict f))
    (hband : ∀ p ∈ closure {x ∈ S | f x ≠ 0}, p ∈ S ∧ k ∈ 𝓝[S] p)
    (hsub : A ⊆ S)
    (hwidth : ∀ x ∈ Y, ∀ p ∈ S, k ∈ 𝓝[S] p → D S x p < E (δ*‖x‖) → p ∈ A) :
    let χ := fluxTurnCut S Y (fun p => ‖p‖) δ
    HasCompactSupport (A.domRestrict (fun z => f z * χ z)) := by
  intro χ
  let C := closure {x ∈ S | f x ≠ 0}
  let a := tubeCutDistance S Y 1
  let K := {p ∈ C | a p ≤ δ*‖p‖/4}
  have hk : IsCompact C := flux_support_compact hc
  have hd : ContinuousOn a C := (tube_cut_distance_continuous hs).mono fun _ h => (hband _ h).1
  have hK : IsCompact K := by
    let : CompactSpace C := isCompact_iff_compactSpace.mp hk
    have h₁ : Continuous (fun x : C => a x) := continuousOn_iff_continuous_domRestrict.mp hd
    have h₂ : Continuous (fun x : C => δ*‖(x:E3)‖/4) :=
      (continuous_const.mul continuous_subtype_val.norm).div_const _
    have he : K = Subtype.val '' {x : C | a x ≤ δ*‖(x:E3)‖/4} := by
      ext p
      exact ⟨fun h => ⟨⟨p,h.1⟩,h.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
    rw [he]
    exact (isClosed_le h₁ h₂).isCompact.image continuous_subtype_val
  have hu : K ⊆ A := by
    intro p h
    obtain ⟨hs',hk'⟩ := hband p h.1
    obtain ⟨x,hx,hd⟩ := full_turn_cut_inside hp hδ hs' h.2
    exact hwidth x hx p hs' hk' hd
  have hK' : IsCompact ((Subtype.val : A → E3) ⁻¹' K) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact hK
    exact fun x hx => ⟨⟨x,hu hx⟩,rfl⟩
  refine HasCompactSupport.of_support_subset_isCompact hK' ?_
  intro p h
  change f p * χ p ≠ 0 at h
  have hp' := hsub p.property
  refine ⟨subset_closure ⟨hp',left_ne_zero_of_mul h⟩,?_⟩
  have hpos := mul_pos hδ.1 (norm_pos_iff.mpr (hp.1 hp').2)
  by_contra! h'
  have hh : 2 ≤ 8*a p / (δ*‖(p:E3)‖) := (le_div_iff₀ hpos).mpr (by linarith only [h'])
  apply right_ne_zero_of_mul h
  unfold χ fluxTurnCut
  split
  · exact max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr hh))
  · rfl

theorem full_turn_cut (hs : embedded_surface S) (hp : proper_in S P₀)
    (hc : ContinuousOn N S) (hn : ∀ y ∈ S, euclideanUnitNormal S y (N y))
    (hks : k ⊆ S) (hφ : Continuous (Function.uncurry Φ)) (h0 : Φ 0 = id)
    (hm : ∀ p ∈ k, ∀ t, Φ t p ∈ k ∧ ‖Φ t p‖ = ‖p‖ ∧
      HasDerivAt (fun s => Φ s p) (tubeCross (N (Φ t p)) (Φ t p)) t)
    (hl : l ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) (1/65536)) (hε : ε ≤ b*l/128)
    (hf : ∃ J, LipschitzOnWith J f S) (hsup : HasCompactSupport (S.domRestrict f))
    (hband : ∀ p ∈ closure {x ∈ S | f x ≠ 0}, p ∈ S ∧ k ∈ 𝓝[S] p)
    (hr : ∀ x ∈ S, f x ≠ 0 → ‖x‖ ≤ 1/8) :
    let G := fullTurnGood S k Φ T l ε
    let A := fullTurnDomain S (Φ T) N (l/2) b
    ∃ χ : E3 → ℝ, LocallyLipschitzOn S χ ∧
      (∀ p ∈ S, χ p ∈ Icc (0:ℝ) 1 ∧ ‖p‖ * ‖gapBaseGradient S χ p‖ ≤ 80/fullTurnWidth l b) ∧
      (∀ x ∈ G, f x ≠ 0 → χ x = 1 ∧ gapBaseGradient S χ x = 0) ∧
      let φ := fun z => f z * χ z
      EqOn φ f G ∧ (∃ J, LipschitzOnWith J φ A) ∧ HasCompactSupport (A.domRestrict φ) := by
  intro G A
  let Y := {x ∈ G | f x ≠ 0}
  let δ := fullTurnWidth l b
  let χ := fluxTurnCut S Y (fun p => ‖p‖) δ
  have hδ := full_turn_width_range hl hb
  have hu : A ⊆ S := fun _ h => h.1
  have hcut (p) (hp' : p ∈ S) := flux_turn_cut (Y := Y) (s := fun p => ‖p‖) hs hp'
    (norm_pos_iff.mpr (hp.1 hp').2) hδ.1 hδ.2
    ⟨S,self_mem_nhdsWithin,fun x _ y _ => by
      rw [edist_dist,Real.dist_eq]
      refine (ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le x y)).trans ?_
      rw [← dist_eq_norm,← edist_dist]
      exact edist_le_intrinsicEDist _ _ _⟩
  have hloc : LocallyLipschitzOn S χ := fun p h => ⟨_,(hcut p h).1⟩
  have htest (p) (hp' : p ∈ S) : ∃ V ∈ 𝓝 p, ∃ J, LipschitzOnWith J χ (S ∩ V) := by
    obtain ⟨J,W,hW,hL⟩ := hloc hp'
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
    exact ⟨V,hV,J,hL.mono (by rwa [inter_comm])⟩
  have hflat (x) (hx : x ∈ G) (hz : f x ≠ 0) : χ x = 1 ∧ gapBaseGradient S χ x = 0 :=
    full_turn_cut_plateau hs hp hδ.1 (hks hx.1) (show x ∈ Y from ⟨hx,hz⟩)
  refine ⟨χ,hloc,?_,hflat,?_⟩
  · intro p hp'
    refine ⟨?_,?_⟩
    · unfold χ fluxTurnCut
      split
      · exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
      exact ⟨le_rfl,zero_le_one⟩
    have h' := (le_div_iff₀ (mul_pos hδ.1 (norm_pos_iff.mpr (hp.1 hp').2))).mp (hcut p hp').2
    exact (le_div_iff₀ hδ.1).mpr (by linarith only [h'])
  intro φ
  obtain ⟨J,hJ⟩ := (tube_product_lip hsup hf htest).1.2
  refine ⟨?_,⟨J,hJ.mono hu⟩,full_turn_cut_support hs hp hδ hsup hband hu ?_⟩
  · intro x hx
    by_cases hz : f x = 0
    · simp [φ,hz]
    simp [φ,(hflat x hx hz).1]
  intro x hx p hp' hk h
  exact full_turn_width hs hp hc hn hks hφ h0 hm hl hb hε hx.1
    (hr x (hks hx.1.1) hx.2) hp' hk h

end RemovableSingularityLean.StableRemoval

/-!
# Energy of the cutoff on the spherical return domain

§7. The derivative of the cutoff costs only the bad
mass. Keep the unweighted surface mass separate for the Hardy
inequality, and the original energy and bad mass in radial units.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure
local notation "ν" => surfaceMeasure E3

variable {S k G : Set E3} {Y N : E3 → E3} {f χ : E3 → ℝ} {l b C E B m : ℝ}

private theorem full_turn_cut_point {u v g j c a z : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hgrad : a ≤ |v| * g + |u| * j) (hz : (|u| * j)^2 ≤ C^2*z) :
    a^2 + (1+c^2)*(u*v)^2 ≤ 2*(g^2 + u^2*c^2) + u^2 + 2*C^2*z := by
  have h₁ := hgrad.trans (add_le_add_left
    (mul_le_of_le_one_left hg ((abs_of_nonneg hv.1).trans_le hv.2)) _)
  have h₂ := pow_le_pow_left₀ ha h₁ 2
  have h₃ : (u*v)^2 ≤ u^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg u) (pow_le_one₀ hv.1 hv.2)
  linarith only [h₂,hz,sq_nonneg (g-|u| * j),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+c^2),
    mul_nonneg (sq_nonneg u) (sq_nonneg c)]

theorem full_turn_energy_change {x : E3} (hx : x ≠ 0) (g v c : ℝ) :
    ‖x‖ ^ (-2 : ℝ) * (‖x‖^2 * g^2 + v^2 * ‖x‖^2 * c^2) = g^2 + v^2*c^2 := by
  rw [Real.rpow_neg (norm_nonneg x),Real.rpow_two,← div_eq_inv_mul,div_eq_iff
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  ring

theorem full_turn_cut_energy (hs : embedded_surface S) (h₀ : ∀ x ∈ S, x ≠ 0)
    (hk : MeasurableSet k) (hks : k ⊆ S) (hG : MeasurableSet G)
    (hsup : ∀ x ∈ S, f x ≠ 0 → x ∈ k)
    (hf : LocallyLipschitzOn S f) (hχ : LocallyLipschitzOn S χ)
    (hc : ∀ p ∈ S, χ p ∈ Icc (0:ℝ) 1 ∧ ‖p‖ * ‖gapBaseGradient S χ p‖ ≤ C)
    (hflat : ∀ x ∈ G, f x ≠ 0 → χ x = 1 ∧ gapBaseGradient S χ x = 0)
    (hi : IntegrableOn (fun x => f x^2) S μ)
    (hiB : IntegrableOn (fun x => f x^2) S ν) (hB : (∫ x in S, f x^2 ∂ν) ≤ B)
    (hbad : (∫ x in k \ G, f x^2 ∂μ) ≤ m)
    (hiE : IntegrableOn (fun x => ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2) S μ)
    (hE : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ E) :
    let A := fullTurnDomain S Y N l b
    let φ := fun z => f z * χ z
    let R := fun x => ‖gapBaseGradient A φ x‖^2 + (1 + gapBaseCurvature A x^2) * φ x^2
    IntegrableOn R A ν → (∫ x in A, R x ∂ν) ≤ 2*E + B + 2*C^2*m := by
  intro A φ R hR
  let W := fun x => ‖x‖^2 * ‖gapBaseGradient S f x‖^2 + f x^2 * ‖x‖^2 * gapBaseCurvature S x^2
  let L := fun x => ‖x‖ ^ (-2 : ℝ) * W x
  let Z := (k \ G).indicator (fun x => ‖x‖ ^ (-2 : ℝ) * f x^2)
  have hu : A ⊆ S := fun _ h => h.1
  have hA : MeasurableSet A := full_turn_domain_measurable hs
  have hsub : k \ G ⊆ S := sdiff_subset.trans hks
  have hS := measurableSet_gap_surface hs
  have hiL : IntegrableOn L S ν := (full_turn_radial_change hS W).1.mp hiE
  have hL : (∫ x in S, L x ∂ν) ≤ E := (full_turn_radial_change hS W).2.symm.trans_le hE
  have hiZ : Integrable Z ν := (integrable_indicator_iff (hk.diff hG)).mpr
    ((full_turn_radial_change (hk.diff hG) _).1.mp (hi.mono_set hsub))
  have hZ : (∫ x in S, Z x ∂ν) ≤ m := by
    unfold Z
    rw [setIntegral_indicator (hk.diff hG),inter_eq_right.mpr hsub]
    exact (full_turn_radial_change (hk.diff hG) (fun x => f x^2)).2.symm.trans_le hbad
  have hz (x : E3) : 0 ≤ Z x := indicator_nonneg
    (fun _ _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)) x
  have hprod := flux_cut_product_ae hs hf hχ
  have hbound := ((hiL.const_mul 2).add hiB).add (hiZ.integrableOn (s := S) |>.const_mul (2*C^2))
  refine (integral_mono_ae hR (IntegrableOn.mono_set hbound hu) ?_).trans
    ((setIntegral_mono_set hbound ?_ (Eventually.of_forall fun _ h => hu h)).trans ?_)
  · filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae_restrict_of_subset hu hprod] with x hx h
    obtain ⟨hκ,hg⟩ := flux_patch_norms hs hx hu (fun _ h => full_turn_domain_open h)
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (h₀ _ (hu hx))
    change ‖gapBaseGradient A φ x‖^2 + (1 + gapBaseCurvature A x^2) * φ x^2 ≤
      2 * L x + f x^2 + 2*C^2 * Z x
    unfold L W
    rw [hg φ,hκ,full_turn_energy_change (h₀ _ (hu hx))]
    refine full_turn_cut_point (hc x (hu hx)).1 (norm_nonneg _) (norm_nonneg _) h ?_
    have hnon := mul_nonneg (sq_nonneg C) (hz x)
    by_cases h₁ : f x = 0
    · simpa only [h₁,abs_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)] using hnon
    by_cases h₂ : x ∈ G
    · rw [(hflat x h₂ h₁).2,norm_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
      exact hnon
    unfold Z
    rw [indicator_of_mem (show x ∈ k \ G from ⟨hsup x (hu hx) h₁,h₂⟩),
      Real.rpow_neg (norm_nonneg x),Real.rpow_two,mul_pow,sq_abs]
    have h₃ := pow_le_pow_left₀ (mul_nonneg hpos.le (norm_nonneg _)) (hc x (hu hx)).2 2
    rw [mul_pow] at h₃
    have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (f x))
    rw [mul_comm (‖x‖^2)⁻¹,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith only [h₄]
  · filter_upwards [ae_restrict_mem hS] with x hx
    change 0 ≤ 2*L x + f x^2 + 2*C^2*Z x
    have h := hz x
    unfold L W
    positivity
  rw [integral_add' ((hiL.const_mul 2).add hiB) (hiZ.integrableOn.const_mul _),
    integral_add' (hiL.const_mul 2) hiB,integral_const_mul,integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL zero_le_two) hB)
    (mul_le_mul_of_nonneg_left hZ (by positivity))

end RemovableSingularityLean.StableRemoval

/-!
# The zeroth-order term of the return estimate

§7. In a sufficiently small punctured chart the
Hardy bound controls ordinary surface mass by the original energy
for radial area. The support may occupy any number of inner bands.
-/

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature IntrinsicFlux
open RemovalCriteria Weights
open scoped Real RealInnerProductSpace ContDiff

local notation "μ" => radialMeasure
local notation "ν" => surfaceMeasure E3
local notation "U" => ball (0 : E3) 1

theorem full_turn_hardy {F : E3 → E3 → ℝ} {S : Set E3} {f : E3 → ℝ} {l L E r : ℝ}
    (hl : 0 < l) (hL : 0 < L)
    (hb : ∀ x ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F x n ∧ F x n ≤ L)
    (hh : ∀ x ∈ U, ∀ (z : E3) (t : ℝ), F x (t • z) = |t| * F x z)
    (hf : ∀ x ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 2 (Function.uncurry F) (x,z))
    (hD : ∀ x ∈ U, ∀ n : E3, ‖n‖ = 1 →
      ‖fderiv ℝ (fun y => F y n) x‖ ≤ L ∧ ‖fderiv ℝ (F x) n‖ ≤ L)
    (hs : embedded_surface S) (hp : proper_in S (U \ {0})) (hstat : stationary F S (U \ {0}))
    (hr : r ≤ min 1 (l/L))
    (hsmall : closure {x ∈ S | f x ≠ 0} ⊆ S ∩ ball (0:E3) r)
    (hlip : ∃ J, LipschitzOnWith J f S) (hc : HasCompactSupport (S.domRestrict f))
    (hiE : IntegrableOn (fun x => ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2) S μ)
    (hE : (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S f x‖^2 +
      f x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂μ) ≤ E) :
    IntegrableOn (fun x => f x^2) S ν ∧
      (∫ x in S, f x^2 ∂ν) ≤ 16*L^2/l^2 * E := by
  let M := S ∩ (ball (0:E3) r \ {0})
  let K := closure {x ∈ S | f x ≠ 0}
  let W := fun x => ‖x‖^2 * ‖gapBaseGradient S f x‖^2 + f x^2 * ‖x‖^2 * gapBaseCurvature S x^2
  have hS := measurableSet_gap_surface hs
  have hM : MeasurableSet M := hS.inter (isOpen_ball.sdiff isClosed_singleton).measurableSet
  have hms : M ⊆ S := inter_subset_left
  have hK : K ⊆ M := fun _ h => ⟨(hsmall h).1,(hsmall h).2,(hp.1 (hsmall h).1).2⟩
  have hk : IsCompact ((Subtype.val : M → E3) ⁻¹' K) := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
    · exact flux_support_compact hc
    exact fun x hx => ⟨⟨x,hK hx⟩,rfl⟩
  obtain ⟨J,hJ⟩ := hlip
  have hsupp : HasCompactSupport (M.domRestrict f) :=
    HasCompactSupport.of_support_subset_isCompact hk fun p h =>
      subset_closure (show (p:E3) ∈ {x ∈ S | f x ≠ 0} from ⟨p.property.1,h⟩)
  obtain ⟨hi,hj,hbound⟩ := growth_hard hl hL hb hh hf hD hs hp hstat hr f
    ⟨J,hJ.mono hms⟩ hsupp
  have hu : EqOn (M.indicator fun x => f x^2) (fun x => f x^2) S := by
    intro x hx
    by_cases h : x ∈ M
    · exact indicator_of_mem h _
    have hz : f x = 0 := by
      by_contra hn
      exact h (hK (subset_closure ⟨hx,hn⟩))
    simp [indicator_of_notMem h,hz]
  have hi' : Integrable (M.indicator fun x => f x^2) ν := (integrable_indicator_iff hM).mpr hi
  refine ⟨hi'.integrableOn.congr_fun hu hS,?_⟩
  rw [← setIntegral_congr_fun hS hu,setIntegral_indicator hM,inter_eq_right.mpr hms]
  have hiW := (full_turn_radial_change hS W).1.mp hiE
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (integral_mono_ae hj (hiW.mono_set hms) ?_).trans
    ((setIntegral_mono_set hiW ?_ (Eventually.of_forall fun _ h => hms h)).trans
      ((full_turn_radial_change hS W).2.symm.trans_le hE))
  · filter_upwards [ae_restrict_mem hM] with x hx
    dsimp only [W]
    rw [full_turn_energy_change (show x ≠ 0 from (hp.1 hx.1).2)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (mem_ball_zero_iff.mp (hp.1 hx.1).1).le)).trans (le_add_of_nonneg_right (by positivity))
  exact Eventually.of_forall fun _ => by dsimp only [W]; positivity

end RemovableSingularityLean.StableRemoval
