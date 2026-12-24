/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.IntrinsicFlux.FluxIntrinsicRatio
public import RemovableSingularityLean.Foundations.Extension
import RemovableSingularityLean.LocalGeometry.LogGapSurfaceTopology
import RemovableSingularityLean.OneSidedCurvature.HigherLipApprox
import RemovableSingularityLean.OneSidedCurvature.HigherWindowShape
import RemovableSingularityLean.RemovalCriteria.CofactorVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Testing the divergence on an open part of the surface

§7. The test only has to be Lipschitz on the surface.
Its support is compact in the open part. There is no continuity
requirement on the negative divergence or the vector field.
-/

public section

namespace RemovableSingularityLean.Weights

open Set Metric Filter Topology MeasureTheory OneSidedCurvature LocalGeometry IntrinsicFlux
open RemovalCriteria
open scoped RealInnerProductSpace ContDiff

local notation "μ" => surfaceMeasure E3
local notation "P₀" => (ball (0 : E3) 1 \ {(0 : E3)})

variable {S O : Set E3} {F : E3 → E3 → ℝ} {D : E3 → ℝ} {V : E3 → E3}

private theorem band_moment_window_gradient (hs : embedded_surface S) (ho : IsOpen O)
    {x : E3} (hx : x ∈ S ∩ O) (f : E3 → ℝ) :
    gapBaseGradient (S ∩ O) f x = gapBaseGradient S f x := by
  obtain ⟨ν,_,_,hn⟩ := exists_measurable_unit_normal hs
  have hn' : euclideanUnitNormal (S ∩ O) x (ν x) := by
    obtain ⟨hν,g,hg,hker⟩ := hn x hx.1
    refine ⟨hν,g,hg.congr ?_,hker⟩
    filter_upwards [ho.mem_nhds hx.2] with z hz
    exact ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩
  rw [higher_window_gradient hs ho hx (hn x hx.1),
    higher_window_gradient (hs.inter_open ho) isOpen_univ ⟨hx,mem_univ _⟩ hn',inter_univ]

private theorem band_moment_lip_limit {K : Set E3} {v : ℕ → E3 → ℝ} {u : E3 → ℝ} {B : ℝ}
    (hs : embedded_surface S) (hc : IsCompact K)
    (hz : ∀ n, ∀ x ∈ S, x ∉ K → v n x = 0)
    (hb : ∀ n, ∀ x ∈ S, |v n x| ≤ B ∧ ‖gapBaseGradient S (v n) x‖ ≤ B)
    (ht : ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => (v n x,gapBaseGradient S (v n) x))
      atTop (𝓝 (u x,gapBaseGradient S u x)))
    (f : (E3 → ℝ) → E3 → ℝ) (M : E3 → ℝ) (hi : IntegrableOn M K μ)
    (hf : ∀ n, IntegrableOn (f (v n)) S μ)
    (hd : ∀ w x, x ∈ S → ‖f w x‖ ≤ M x * max |w x| ‖gapBaseGradient S w x‖)
    (hl : ∀ x ∈ S, Tendsto (fun n => (v n x,gapBaseGradient S (v n) x))
      atTop (𝓝 (u x,gapBaseGradient S u x)) → Tendsto (fun n => f (v n) x) atTop (𝓝 (f u x))) :
    IntegrableOn (f u) S μ ∧ Tendsto (fun n => ∫ x in S, f (v n) x ∂μ) atTop
      (𝓝 (∫ x in S, f u x ∂μ)) := by
  let L := K.indicator fun x => |M x| * B
  have hL : Integrable L ((μ).restrict S) :=
    ((integrable_indicator_iff hc.measurableSet).mpr (hi.abs.mul_const B)).integrableOn
  have hmem := ae_restrict_mem («μ» := surfaceMeasure E3) (measurableSet_gap_surface hs)
  have hdom (n) : ∀ᵐ x ∂(μ).restrict S, ‖f (v n) x‖ ≤ L x := by
    filter_upwards [hmem] with x hx
    refine (hd _ _ hx).trans ?_
    by_cases h : x ∈ K
    · rw [show L x = |M x| * B from indicator_of_mem h _]
      exact mul_le_mul (le_abs_self _) (max_le (hb n x hx).1 (hb n x hx).2)
        (le_max_of_le_left (abs_nonneg _)) (abs_nonneg _)
    have he : v n =ᶠ[𝓝[S] x] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hc.isClosed.isOpen_compl.mem_nhds h)] with y hy hyk
      exact hz n y hy hyk
    have hg : gapBaseGradient S (v n) x = 0 := by
      simp only [gapBaseGradient,gapTangentialGradient,gradientWithin,he.fderivWithin_eq_of_mem hx,
        fderivWithin_const_apply,map_zero,inner_zero_right,zero_smul,sub_zero]
    simp [hz n x hx h,hg,L,h]
  have hlim : ∀ᵐ x ∂(μ).restrict S, Tendsto (fun n => f (v n) x) atTop (𝓝 (f u x)) := by
    filter_upwards [ht,hmem] with x htx hx using hl x hx htx
  have hmeas (n) := (hf n).aestronglyMeasurable
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim,
    hasFiniteIntegral_of_dominated_convergence hL.hasFiniteIntegral hdom hlim⟩,
    tendsto_integral_of_dominated_convergence L hmeas hL hdom hlim⟩

/-- On each relatively open window use the physical flux and the
same negative divergence as in the compactly supported smooth tests. -/
theorem band_moment_lip_test (hs : embedded_surface S) (hp : proper_in S P₀)
    (ho : IsOpen O) (hu : O ⊆ P₀) (u : E3 → ℝ)
    (hl : ∃ C, LipschitzOnWith C u (S ∩ O)) (hk : HasCompactSupport ((S ∩ O).domRestrict u)) :
    let T := S ∩ O
    let Y := fun x => fluxIntrinsicTensor F S x (V x)
    let f := fun (w : E3 → ℝ) x => w x * D x
    let g := fun (w : E3 → ℝ) x => ⟪Y x,gapBaseGradient S w x⟫
    (∀ K ⊆ T, IsCompact K → IntegrableOn D K μ) →
    (∀ K ⊆ T, IsCompact K → IntegrableOn (fun x => ‖Y x‖) K μ) →
    (∀ w : E3 → ℝ, ContDiff ℝ 1 w → IsCompact (S ∩ tsupport w) → S ∩ tsupport w ⊆ T →
      IntegrableOn (f w) S μ ∧ IntegrableOn (g w) S μ ∧
        (∫ x in S, f w x ∂μ) = ∫ x in S, g w x ∂μ) →
    IntegrableOn (f u) T μ ∧ IntegrableOn (g u) T μ ∧
      (∫ x in T, f u x ∂μ) = ∫ x in T, g u x ∂μ := by
  intro T Y f g hD hY htest
  have hs' := hs.inter_open ho
  obtain ⟨v,K,B,hc,hks,hv,hz,hb,ht⟩ := higher_lip_approx hs' ho inter_subset_right hl hk
  have h (n) : IntegrableOn (f (v n)) T μ ∧ IntegrableOn (g (v n)) T μ ∧
      (∫ x in T, f (v n) x ∂μ) = ∫ x in T, g (v n) x ∂μ := by
    obtain ⟨hd,hk',ht'⟩ := hv n
    obtain ⟨hf,hg,he⟩ := htest _ hd (hp.isCompact_inter hk'.isCompact (ht'.trans hu))
      (inter_subset_inter (Subset.refl _) ht')
    refine ⟨hf.mono_set inter_subset_left,hg.mono_set inter_subset_left,?_⟩
    have he' (x) (hx : x ∈ S \ T) : x ∉ tsupport (v n) := fun h => hx.2 ⟨hx.1,ht' h⟩
    have hm := measurableSet_gap_surface hs
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm inter_subset_left
      (f := f (v n)) ?_).symm.trans (he.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm
        inter_subset_left (f := g (v n)) ?_))
    · intro x hx
      simp [f,image_eq_zero_of_notMem_tsupport (he' x hx)]
    intro x hx
    have he'' := notMem_tsupport_iff_eventuallyEq.mp (he' x hx)
    simp [g,gapBaseGradient,gapTangentialGradient,gradientWithin,he''.fderivWithin_eq_of_nhds]
  obtain ⟨hf,htf⟩ := band_moment_lip_limit hs' hc hz hb ht f _ (hD K hks hc).abs
    (fun n => (h n).1) (fun w x _ => by
      rw [show f w x = w x * D x from rfl,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    (fun x _ hx => by
      have h₀ : Tendsto (fun n => v n x) atTop (𝓝 (u x)) := hx.fst_nhds
      exact h₀.mul_const (D x))
  obtain ⟨hg,htg⟩ := band_moment_lip_limit hs' hc hz hb ht g _ (hY K hks hc)
    (fun n => (h n).2.1) (fun w x hx => by
      rw [band_moment_window_gradient hs ho hx]
      exact (norm_inner_le_norm (𝕜 := ℝ) (Y x) (gapBaseGradient S w x)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
    (fun x hx htx => by
      simp only [band_moment_window_gradient hs ho hx] at htx
      exact (tendsto_const_nhds (x := Y x)).inner (𝕜 := ℝ) htx.snd_nhds)
  exact ⟨hf,hg,tendsto_nhds_unique (htf.congr' (Eventually.of_forall fun n => (h n).2.2)) htg⟩

end RemovableSingularityLean.Weights