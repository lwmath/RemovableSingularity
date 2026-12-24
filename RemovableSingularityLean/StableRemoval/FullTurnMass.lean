/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.StableRemoval.FullTurnAnnuli
public import RemovableSingularityLean.StableRemoval.FullTurnLimit
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.RemovalCriteria.WhiteAnnulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-radius mass for Lipschitz tests

§7. Use a continuous cutoff in the relative radius
when passing to the limit in the polar estimate. The area cost
is dominated by the original energy and the given inverse moment.
The parameter ε can be chosen after fixing the relative radius.
-/

public section

namespace RemovableSingularityLean.StableRemoval

open Set Metric Filter Topology MeasureTheory LocalGeometry OneSidedCurvature RemovalCriteria Weights
open scoped ENNReal ContDiff RealInnerProductSpace

local notation "U" => ball (0 : E3) 1
local notation "P₀" => U \ {(0 : E3)}
local notation "μ" => surfaceMeasure E3
local notation "E" => ENNReal.ofReal
local notation "ν" => radialMeasure

private theorem full_turn_mass_cut {S : Set E3} {a : ℝ} (hs : embedded_surface S)
    (hp : proper_in S P₀) (ha : 0 < a) :
    ∃ χ : E3 → ℝ, ContinuousOn χ S ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x ∈ S, χ x ≤ 1 ∧ (0 < χ x → ‖x‖ < 3/16 ∧ relativeCurvatureRadius S x < a)) ∧
      ∀ x ∈ S, ‖x‖ < 1/8 → relativeCurvatureRadius S x < a/2 → χ x = 1 := by
  let d := relativeCurvatureRadius S
  let χ := fun x => max 0 (min 1 (min (3 - 16*‖x‖) (2 - 2*d x/a)))
  refine ⟨χ,?_,fun _ => le_max_left _ _,?_,?_⟩
  · have hc : ContinuousOn d S := initial_radius_continuous hs hp
    exact continuousOn_const.sup (continuousOn_const.inf
      ((continuousOn_const.sub (continuousOn_const.mul continuous_norm.continuousOn)).inf
        (continuousOn_const.sub ((continuousOn_const.mul hc).div_const a))))
  · intro x _
    refine ⟨max_le zero_le_one (min_le_left _ _),?_⟩
    intro h
    have h' := (lt_min_iff.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))).2
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h'
    have h' := (div_lt_iff₀ ha).mp (sub_pos.mp h₂)
    exact ⟨by linarith only [h₁],show d x < a by linarith only [h']⟩
  · intro x _ hx hd
    have hu : 2*d x/a ≤ 1 := (div_le_iff₀ ha).mpr (by
      change d x < a/2 at hd
      linarith only [hd])
    have hh : 1 ≤ min (3 - 16*‖x‖) (2 - 2*d x/a) :=
      le_min (by linarith only [hx]) (by linarith only [hu])
    unfold χ
    rw [min_eq_left hh,max_eq_right zero_le_one]

private theorem full_turn_cost_numeric {ε η r D : ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) (hr : 0 < r) (hd : 0 < D/r) (hu : D/r ≤ 1)
    (κ f g : ℝ) :
    fullTurnRayCost ε κ D f g ≤
      r ^ (-2 : ℝ) * ((1+ε⁻¹)*(r^2*g^2 + f^2*r^2*κ^2) + ε*(f^2*(D/r)^(-(2+η)))) := by
  have hpow : (D/r) ^ (-2 : ℝ) ≤ (D/r) ^ (-(2+η)) :=
    Real.rpow_le_rpow_of_exponent_ge hd hu (by linarith only [hη])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (sq_nonneg f)) hε.le))
      (Real.rpow_nonneg hr.le _))
  have hd' : 0 < D := (div_pos_iff_of_pos_right hr).mp hd
  rw [Real.rpow_neg hr.le,Real.rpow_two,Real.rpow_neg hd.le,Real.rpow_two]
  unfold fullTurnRayCost
  calc
    _ ≤ κ^2*f^2 + ε*(f/D)^2 + ε⁻¹*g^2 + (g^2 + ε⁻¹*(κ^2*f^2)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by field_simp; ring

private theorem full_turn_mass_charge {S : Set E3} {ε η b : ℝ} {w χ : E3 → ℝ}
    (hs : embedded_surface S) (hp : proper_in S P₀) (hb : 0 ≤ b) (hε : 0 < ε)
    (hη : 0 ≤ η) (hχ : ∀ x, 0 ≤ χ x)
    (hpol : (∫⁻ x in S, E (‖x‖ ^ (-2 : ℝ) * (χ x * w x ^ 2)) ∂μ) ≤
      E b * ∫⁻ x in S, E (fullTurnAreaCost S ε w x) ∂μ) :
    let M := fun x => χ x * w x ^ 2
    let A := fun x => ‖x‖^2 * ‖gapBaseGradient S w x‖^2 +
      w x^2 * ‖x‖^2 * gapBaseCurvature S x^2
    let J := fun x => w x^2 * relativeCurvatureRadius S x ^ (-(2+η))
    IntegrableOn M S ν → IntegrableOn A S ν → IntegrableOn J S ν →
      (∫ x in S, M x ∂ν) ≤ b * ((1+ε⁻¹)*(∫ x in S, A x ∂ν) + ε*(∫ x in S, J x ∂ν)) := by
  intro M A J hiM hiA hiJ
  let G := fun x => (1+ε⁻¹)*A x + ε*J x
  have hm := measurableSet_gap_surface hs
  have hiG : IntegrableOn G S ν := (hiA.const_mul _).add (hiJ.const_mul _)
  have he : (∫ x in S, G x ∂ν) =
      (1+ε⁻¹)*(∫ x in S, A x ∂ν) + ε*(∫ x in S, J x ∂ν) := by
    unfold G
    rw [integral_add (hiA.const_mul _) (hiJ.const_mul _),integral_const_mul,integral_const_mul]
  have hnn : 0 ≤ᵐ[(μ).restrict S] (fun x => ‖x‖ ^ (-2 : ℝ) * M x) :=
    Eventually.of_forall fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (hχ x) (sq_nonneg _))
  have hcost : ∀ᵐ x ∂(μ).restrict S, fullTurnAreaCost S ε w x ≤ ‖x‖ ^ (-2 : ℝ) * G x := by
    filter_upwards [ae_restrict_mem hm] with x hx
    have hr := norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2)
    have hd := full_turn_radius_pos hs hp hx
    have hu : fullTurnRadius S x ≤ ‖x‖ :=
      (cappedRadius_le_cap (div_nonneg hr.le (by norm_num : (0:ℝ) ≤ 100)) S x).trans
        (by linarith only [hr])
    exact full_turn_cost_numeric hε hη hr (div_pos hd hr)
      ((div_le_iff₀ hr).mpr (by rwa [one_mul])) _ _ _
  have hgnn : 0 ≤ᵐ[(μ).restrict S] (fun x => ‖x‖ ^ (-2 : ℝ) * G x) :=
    hcost.mono fun _ h => (full_turn_cost_nonneg hε _ _ _ _).trans h
  obtain ⟨hm₁,hm₂⟩ := full_turn_radial_change hm M
  obtain ⟨hg₁,hg₂⟩ := full_turn_radial_change hm G
  rw [← he,hm₂,hg₂]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb (integral_nonneg_of_ae hgnn))).mp
  rw [ENNReal.ofReal_mul hb,ofReal_integral_eq_lintegral_ofReal (hm₁.mp hiM) hnn,
    ofReal_integral_eq_lintegral_ofReal (hg₁.mp hiG) hgnn]
  exact hpol.trans (mul_le_mul_right (lintegral_mono_ae (hcost.mono fun _ h =>
    ENNReal.ofReal_le_ofReal h)) _)

/-- A fixed radius a/2 costs the energy with coefficient 1 + ε⁻¹
and the inverse moment with coefficient ε. The constants are selected
before the surface, radius, exponent or test. -/
theorem full_turn_mass {F : E3 → E3 → ℝ} {l : ℝ} (hl : 0 < l)
    (hb : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → l ≤ F y n)
    (hh : ∀ y ∈ U, ∀ (z : E3) (t : ℝ), F y (t • z) = |t| * F y z)
    (hf : ∀ y ∈ U, ∀ z, z ≠ 0 → ContDiffAt ℝ 3 (Function.uncurry F) (y, z))
    (hell : ∀ y ∈ U, ∀ n : E3, ‖n‖ = 1 → ∀ w, ⟪n, w⟫ = 0 →
      l * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (F y)) n w w) :
    ∃ B τ : ℝ, 0 < B ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ {S : Set E3} {a ε η : ℝ} {w : E3 → ℝ},
      embedded_surface S → proper_in S P₀ → stationary F S P₀ →
      a ∈ Ioc (0:ℝ) τ → 0 < ε → 0 ≤ η →
      (∃ J, LipschitzOnWith J w S) → HasCompactSupport (S.domRestrict w) →
      (∀ y ∈ S, w y ≠ 0 → ‖y‖ < 1/8) →
      (∫ x in {x ∈ S | relativeCurvatureRadius S x < a/2}, w x ^ 2 ∂ν) ≤
        B*a^2 * ((1+ε⁻¹) * (∫ x in S, ‖x‖^2 * ‖gapBaseGradient S w x‖^2 +
          w x^2 * ‖x‖^2 * gapBaseCurvature S x^2 ∂ν) +
          ε*(∫ x in S, w x^2 * relativeCurvatureRadius S x ^ (-(2+η)) ∂ν)) := by
  obtain ⟨B,τ,hB,hτ,hτ',hest⟩ := full_turn_annuli hl hb hh hf hell
  refine ⟨B,τ,hB,hτ,hτ',?_⟩
  intro S a ε η w hs hp hstat ha hε hη hw hk hsmall
  obtain ⟨χ,hχc,hχ₀,hχ,hχ₁⟩ := full_turn_mass_cut hs hp ha.1
  have ho : IsOpen P₀ := isOpen_ball.sdiff isClosed_singleton
  have h₀ : (0:E3) ∉ P₀ := fun h => h.2 rfl
  obtain ⟨v,hv,hlim⟩ := full_turn_lip_approx hs ho hp.1 h₀ hw hk
  let A := S ×ˢ (univ : Set (ℝ × E3))
  have hx : ContinuousOn Prod.fst A := continuous_fst.continuousOn
  have hz : ContinuousOn (fun p => p.2.1 ^ 2) A := continuous_snd.fst.continuousOn.pow 2
  have hr := hx.norm.pow 2
  have hκ := (continuousOn_gapBaseCurvature hs).comp hx (fun _ hp => hp.1)
  have hc := (hχc.comp hx (fun _ hp => hp.1)).mul hz
  have hd : ContinuousOn (fun x => relativeCurvatureRadius S x ^ (-(2+η))) S := by
    refine (initial_radius_continuous hs hp).rpow_const (fun x hx => .inl ?_)
    exact (div_pos (full_turn_radius_pos hs hp hx)
      (norm_pos_iff.mpr (show x ≠ 0 from (hp.1 hx).2))).ne'
  obtain ⟨hm,hiM,htM⟩ := hlim (fun p => χ p.1 * p.2.1 ^ 2) hc (fun _ _ => by simp)
  obtain ⟨he,_,htE⟩ := hlim (fun p => ‖p.1‖ ^ 2 * ‖p.2.2‖ ^ 2 +
      p.2.1 ^ 2 * ‖p.1‖ ^ 2 * gapBaseCurvature S p.1 ^ 2)
    ((hr.mul (continuous_snd.snd.continuousOn.norm.pow 2)).add
      ((hz.mul hr).mul (hκ.pow 2))) (fun _ _ => by simp)
  obtain ⟨hj,_,htJ⟩ := hlim (fun p => p.2.1 ^ 2 * relativeCurvatureRadius S p.1 ^ (-(2+η)))
    (hz.mul (hd.comp hx (fun _ hp => hp.1))) (fun _ _ => by simp)
  have hbound := le_of_tendsto_of_tendsto' htM
    (((htE.const_mul (1+ε⁻¹)).add (htJ.const_mul ε)).const_mul (B*a^2)) (fun n =>
      full_turn_mass_charge hs hp (by positivity) hε hη hχ₀
        (hest hs hp hstat ha hε (hv n).1 hχ) (hm n) (he n) (hj n))
  let D := {x ∈ S | relativeCurvatureRadius S x < a/2}
  let M := fun x => χ x * w x ^ 2
  have hsub : D ⊆ S := fun _ h => h.1
  have hcmp : EqOn (fun x => w x ^ 2) M D := by
    intro x hx
    by_cases hw' : w x = 0
    · simp [M,hw']
    · unfold M
      rw [hχ₁ x hx.1 (hsmall x hx.1 hw') hx.2,one_mul]
  have hmeas : MeasurableSet D := by
    have heq : D = ((↑) : S → E3) '' {z : S | relativeCurvatureRadius S z < a/2} := by
      ext z
      constructor
      · exact fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩
      · rintro ⟨w,hw',rfl⟩
        exact ⟨w.property,hw'⟩
    have hu : Measurable (fun z : S => relativeCurvatureRadius S z) :=
      (continuousOn_iff_continuous_domRestrict.mp (initial_radius_continuous hs hp)).measurable
    rw [heq]
    exact (measurableSet_gap_surface hs).subtype_image (measurableSet_lt hu measurable_const)
  rw [setIntegral_congr_fun hmeas hcmp]
  exact (setIntegral_mono_set hiM (Eventually.of_forall fun x => mul_nonneg (hχ₀ _) (sq_nonneg _))
    (Eventually.of_forall fun _ h => hsub h)).trans hbound

end RemovableSingularityLean.StableRemoval
