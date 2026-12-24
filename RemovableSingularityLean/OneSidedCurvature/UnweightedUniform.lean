/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.OneSidedCurvature.Unweighted
public import RemovableSingularityLean.OneSidedCurvature.MassCutoff
public import RemovableSingularityLean.OneSidedCurvature.MassCutGradient
import RemovableSingularityLean.Foundations.Extension

/-!
# A uniform choice of the cutoff in the unweighted estimate

§4. Fix a compact intermediate region before the surface.
Its cutoff and ambient derivative bound give a common constant over all
patches satisfying the two preceding inequalities with common data.
-/

public section

namespace RemovableSingularityLean.OneSidedCurvature

open Set MeasureTheory LocalGeometry
open scoped ENNReal ContDiff

theorem unweighted_uniform {K U : Set E3} (hk : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U)
    {η₀ η₁ a A B : ℝ} (hη : 0 < η₀) (hη' : η₀ < η₁) (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S V : Set E3} {μ : Measure E3} {d : ℝ},
      let q := 2 + η₁
      let κ := gapBaseCurvature S
      embedded_surface S → proper_in S U → 0 < d → S ∩ V ⊆ S ∩ K →
      (∀ u : E3 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U → (∀ x, 0 ≤ u x) →
        (∫⁻ x in S ∩ U, ENNReal.ofReal ((1 + κ x) ^ q * u x ^ q) ∂μ) ≤
          ENNReal.ofReal B * (∫⁻ x in S ∩ U,
            ENNReal.ofReal (‖gapBaseGradient S u x‖ ^ q + u x ^ q) ∂μ)) →
      (∀ t ∈ Ioc 0 a, μ {x ∈ S ∩ V | cappedRadius S d x < t} ≤
        ENNReal.ofReal (A * t ^ q) * ∫⁻ x in S ∩ K, massEnergy S q (fun _ => 1) x ∂μ) →
      (∫⁻ x in S ∩ V, ENNReal.ofReal (cappedRadius S d x ^ (-(2 + η₀))) ∂μ) ≤
        ENNReal.ofReal C * μ (S ∩ U) := by
  obtain ⟨u,L,hc,hsupp,hU,hval,hone,hL,hder⟩ := mass_cutoff hk ho hu
  obtain ⟨C,hC,h⟩ := unweighted_of_mass_and_higher hη hη' ha hA hB hL
  refine ⟨C,hC,?_⟩
  intro S V μ d q κ hs hp hd hV hhi hmass
  refine h (u := u) hs hd hV (inter_subset_inter (Subset.refl S) hu) (hp.isCompact_inter hk hu).measurableSet
    (fun x hx => hone x hx.2) (fun x hx => ⟨(hval x).1,(hval x).2,?_⟩)
    (hhi u hc hsupp hU (fun x => (hval x).1)) ?_
  · exact (mass_cut_gradient hs hx.1 (hc.differentiable one_ne_zero x)).trans (hder x)
  · intro t ht
    rw [setLIntegral_const,abs_one,Real.one_rpow,ENNReal.ofReal_one,one_mul]
    exact hmass t ht

end RemovableSingularityLean.OneSidedCurvature
