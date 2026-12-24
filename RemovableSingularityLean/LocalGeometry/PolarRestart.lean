/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.PolarVariation
public import RemovableSingularityLean.LocalGeometry.GraphLocalFlow
public import RemovableSingularityLean.LocalGeometry.GraphUniqueness
public import RemovableSingularityLean.LocalGeometry.FlowRestart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Restarting the angular derivative on a compact segment

§2. At each time, differentiate a short restart with respect
to the angle, then use the covariant form of its Jacobi equation at zero.
Only continuous second derivatives of the graph are used.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Phase" => E × E

/-- The angular derivative of a C¹ family of geodesics gives a differentiable
covariant pair at a unit-speed member of the family. -/
theorem hasDerivAt_polarCovariantPair {u : E → ℝ} {U : Set E} {A B : Set ℝ}
    {Φ : ℝ × ℝ → Phase} {t θ : ℝ}
    (hd : Module.finrank ℝ E = 2) (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hA : IsOpen A) (hB : IsOpen B) (hΦ : ContDiffOn ℝ 1 Φ (A ×ˢ B))
    (hz : ∀ φ ∈ B, IsIntegralCurveOn (fun s => Φ (s, φ)) (fun _ => graphSpray u) A)
    (hm : ∀ s ∈ A, ∀ φ ∈ B, (Φ (s, φ)).1 ∈ U)
    (ht : t ∈ A) (hθ : θ ∈ B)
    (hv : graphMetric (fderiv ℝ u (Φ (t, θ)).1) (Φ (t, θ)).2 (Φ (t, θ)).2 = 1) :
    let V := fun s => polarCovariantPair u (Φ (s, θ)) (deriv (fun φ => Φ (s, φ)) θ)
    HasDerivAt V (polarSystem u (Φ (t, θ)) (V t)) t := by
  let x := Φ (t, θ)
  let w := deriv (fun φ => Φ (t, φ)) θ
  have hx : MapsTo Prod.fst {x} U := by
    rintro y (rfl : y = x)
    exact hm t ht θ hθ
  obtain ⟨W, K, R, Ψ, hW, hsub, _, _, hKU, hR, h0, hsol, hstay, _, _, hex, hD⟩ :=
    exists_local_graph_flow hd ho hu isCompact_singleton hx
  have hw : x ∈ W := hsub (mem_singleton x)
  obtain ⟨P, Z, hP, hZ⟩ := hex x hw
  let z := fun s => Ψ s x
  have he : z 0 = x := h0 _ hw
  have hv' : graphMetric (fderiv ℝ u (z 0).1) (z 0).2 (z 0).2 = 1 := by rw [he]; exact hv
  have hder := hasDerivAt_graphVariation_zero (z := z) hR ho hu (hsol x hw)
    (fun s hs => hKU (hstay x hw hs)) hP hZ hv' w
  rw [he, ← sub_self t] at hder
  have hshift := (hder.scomp (h := fun s => s - t) t ((hasDerivAt_id' t).sub_const t)).congr_deriv (one_smul _ _)
  have htθ : DifferentiableAt ℝ (fun φ => Φ (t, φ)) θ :=
    ((hΦ.contDiffAt ((hA.prod hB).mem_nhds (show (t, θ) ∈ A ×ˢ B from
      ⟨ht, hθ⟩))).differentiableAt one_ne_zero).comp θ
        (hasFDerivAt_prodMk_right t θ).differentiableAt
  have hw' : ∀ᶠ φ in 𝓝 θ, Φ (t, φ) ∈ W := htθ.continuousAt.eventually (hW.eventually_mem hw)
  obtain ⟨a, b, ht', hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds ht)
  let D : Set Phase := Prod.fst ⁻¹' U
  have heq : ∀ {I : Set ℝ}, Convex ℝ I → ∀ {f g : ℝ → Phase},
      IsIntegralCurveOn f (fun _ => graphSpray u) I →
      IsIntegralCurveOn g (fun _ => graphSpray u) I →
      MapsTo f I D → MapsTo g I D → ∀ {s : ℝ}, s ∈ I → f s = g s → EqOn f g I := by
    intro I hI f g hf hg hmf hmg s hs e
    exact eqOn_graph_integralCurve hd ho hu hI hf hg (fun _ h => hmf h) (fun _ h => hmg h) hs e
  have hsmall : ∀ᶠ s in 𝓝 t, s - t ∈ Ioo (-R) R :=
    (continuousAt_id.sub continuousAt_const).eventually
      (isOpen_Ioo.eventually_mem (show t - t ∈ Ioo (-R) R by simpa using hR))
  refine hshift.congr_of_eventuallyEq ?_
  filter_upwards [hsmall, Ioo_mem_nhds ht'.1 ht'.2] with s hs hs'
  have hre : (fun φ => Φ (s, φ)) =ᶠ[𝓝 θ] fun φ => Ψ (s - t) (Φ (t, φ)) := by
    filter_upwards [hB.eventually_mem hθ, hw'] with φ hφ hφ'
    exact (flow_restart_of_unique (D := D) hR h0 hsol
      (fun y hy _ h => hKU (hstay y hy h)) heq (convex_Ioo a b)
      ((hz φ hφ).mono hsub') (fun r hr => hm r (hsub' hr) φ hφ)
      ht' hs' hφ' (Ioo_subset_Icc_self hs)).symm
  have hd' := ((hD x hw P Z hP hZ _ hs).comp_hasDerivAt θ
    htθ.hasDerivAt).congr_of_eventuallyEq hre
  exact congrArg₂ (polarCovariantPair u) hre.eq_of_nhds hd'.deriv

end RemovableSingularityLean.LocalGeometry
