/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.LogGapAverage
public import RemovableSingularityLean.LocalGeometry.LogGapGradient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Subtracting the weak Euler equations

§2 of `gaplemma`. The two endpoint equations and the construction of
approximating tests are separate inputs. Only the difference of the endpoint
integrands needs a common integrable bound in the approximation argument.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : E → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]

/-- Value and tangential gradient in the chart, using the same metric for height and test. -/
@[expose] noncomputable def gapTestJet
    (R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x) (ψ : E → ℝ) (x : E) : ℝ × T x :=
  (ψ x, R x (fderiv ℝ ψ x))

/-- The first variation at the prescribed height and gradient, applied to the test jet. -/
@[expose] noncomputable def gapEulerIntegrand
    (R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x) (L : ∀ x, ℝ × T x → ℝ)
    (w : ∀ x, ℝ × T x) (ψ : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ (L x) (w x) (gapTestJet R ψ x)

variable [MeasurableSpace E] {μ : Measure E} {s : Set E}
  {R : ∀ x, (E →L[ℝ] ℝ) →ₗ[ℝ] T x} {L : ∀ x, ℝ × T x → ℝ} {h ψ : E → ℝ}

private theorem sub_euler_integrals
    (h₁ : IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) ψ) s μ ∧
      (∫ x in s, gapEulerIntegrand R L (gapTestJet R h) ψ x ∂μ) = 0)
    (h₀ : IntegrableOn (gapEulerIntegrand R L 0 ψ) s μ ∧
      (∫ x in s, gapEulerIntegrand R L 0 ψ x ∂μ) = 0) :
    let F := gapEulerIntegrand R L (gapTestJet R h) ψ - gapEulerIntegrand R L 0 ψ
    IntegrableOn F s μ ∧ (∫ x in s, F x ∂μ) = 0 := by
  refine ⟨h₁.1.sub h₀.1, ?_⟩
  simp only [Pi.sub_apply, integral_sub h₁.1 h₀.1, h₁.2, h₀.2, sub_zero]

/-- Dominated passage for test jets. This also proves integrability of the limit,
without a separate measurability hypothesis on the tangent bundle. -/
theorem sub_euler_integrals_of_tendsto {η : ℕ → E → ℝ} {G : E → ℝ}
    (h₁ : ∀ n, IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) (η n)) s μ ∧
      (∫ x in s, gapEulerIntegrand R L (gapTestJet R h) (η n) x ∂μ) = 0)
    (h₀ : ∀ n, IntegrableOn (gapEulerIntegrand R L 0 (η n)) s μ ∧
      (∫ x in s, gapEulerIntegrand R L 0 (η n) x ∂μ) = 0)
    (hjet : ∀ᵐ x ∂μ.restrict s,
      Tendsto (fun n => gapTestJet R (η n) x) atTop (𝓝 (gapTestJet R ψ x)))
    (hG : IntegrableOn G s μ)
    (hb : ∀ n, ∀ᵐ x ∂μ.restrict s,
      |gapEulerIntegrand R L (gapTestJet R h) (η n) x -
        gapEulerIntegrand R L 0 (η n) x| ≤ G x) :
    let F := gapEulerIntegrand R L (gapTestJet R h) ψ - gapEulerIntegrand R L 0 ψ
    IntegrableOn F s μ ∧ (∫ x in s, F x ∂μ) = 0 := by
  intro F
  let A := fun n => gapEulerIntegrand R L (gapTestJet R h) (η n) - gapEulerIntegrand R L 0 (η n)
  have he (n : ℕ) : IntegrableOn (A n) s μ ∧ (∫ x in s, A n x ∂μ) = 0 :=
    sub_euler_integrals (h₁ n) (h₀ n)
  have hm (n : ℕ) : AEStronglyMeasurable (A n) (μ.restrict s) := (he n).1.1
  have hlim : ∀ᵐ x ∂μ.restrict s, Tendsto (fun n => A n x) atTop (𝓝 (F x)) := by
    filter_upwards [hjet] with x hx
    have H (w : ℝ × T x) := ((fderiv ℝ (L x) w).continuous.tendsto (gapTestJet R ψ x)).comp hx
    exact (H (gapTestJet R h x)).sub (H 0)
  have hbound (n : ℕ) : ∀ᵐ x ∂μ.restrict s, ‖A n x‖ ≤ G x := by
    simpa only [A, Pi.sub_apply, Real.norm_eq_abs] using hb n
  constructor
  · refine Integrable.mono' hG (aestronglyMeasurable_of_tendsto_ae atTop hm hlim) ?_
    filter_upwards [hlim, ae_all_iff.mpr hbound] with x hx hbx
    exact le_of_tendsto' hx.norm hbx
  · have hi := tendsto_integral_of_dominated_convergence G hm hG hbound hlim
    refine tendsto_nhds_unique hi ?_
    simpa only [fun n => (he n).2] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))

variable [∀ x, FiniteDimensional ℝ (T x)]

private theorem gapWeakIntegrand_of_euler_difference
    (hL : ∀ᵐ x ∂μ.restrict s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (L x) (t • gapTestJet R h x))
    (hsub : let F := gapEulerIntegrand R L (gapTestJet R h) ψ - gapEulerIntegrand R L 0 ψ
      IntegrableOn F s μ ∧ (∫ x in s, F x ∂μ) = 0) :
    let w := gapTestJet R h
    let W := gapWeakIntegrand R (fun x => gapP (L x) (w x)) (fun x => gapB (L x) (w x))
      (fun x => gapC (L x) (w x)) h ψ
    IntegrableOn W s μ ∧ (∫ x in s, W x ∂μ) = 0 := by
  intro w W
  have he : gapEulerIntegrand R L w ψ - gapEulerIntegrand R L 0 ψ =ᵐ[μ.restrict s] W := by
    filter_upwards [hL] with x hx
    exact fderiv_sub_zero_eq_gap hx (ψ x) (R x (fderiv ℝ ψ x))
  exact ⟨hsub.1.congr_fun_ae he, (integral_congr_ae he.symm).trans hsub.2⟩

/-- Subtraction and segment averaging for any common test of the two equations. -/
theorem gapWeakIntegrand_of_euler
    (hL : ∀ᵐ x ∂μ.restrict s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (L x) (t • gapTestJet R h x))
    (h₁ : IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) ψ) s μ ∧
      (∫ x in s, gapEulerIntegrand R L (gapTestJet R h) ψ x ∂μ) = 0)
    (h₀ : IntegrableOn (gapEulerIntegrand R L 0 ψ) s μ ∧
      (∫ x in s, gapEulerIntegrand R L 0 ψ x ∂μ) = 0) :
    let w := gapTestJet R h
    let W := gapWeakIntegrand R (fun x => gapP (L x) (w x)) (fun x => gapB (L x) (w x))
      (fun x => gapC (L x) (w x)) h ψ
    IntegrableOn W s μ ∧ (∫ x in s, W x ∂μ) = 0 :=
  gapWeakIntegrand_of_euler_difference hL (sub_euler_integrals h₁ h₀)

/-- §2, with the endpoint equations for compactly supported C¹ tests.
The approximation input gives convergence of values and gradients in each
fiber almost everywhere and an integrable majorant for the difference. -/
theorem gapWeakIntegrand_of_euler_approx
    (hL : ∀ᵐ x ∂μ.restrict s, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (L x) (t • gapTestJet R h x))
    (h₁ : ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      IntegrableOn (gapEulerIntegrand R L (gapTestJet R h) η) s μ ∧
        (∫ x in s, gapEulerIntegrand R L (gapTestJet R h) η x ∂μ) = 0)
    (h₀ : ∀ η : E → ℝ, HasCompactSupport (s.domRestrict η) → ContDiffOn ℝ 1 η s →
      IntegrableOn (gapEulerIntegrand R L 0 η) s μ ∧
        (∫ x in s, gapEulerIntegrand R L 0 η x ∂μ) = 0)
    (happrox : ∀ ψ : E → ℝ, HasCompactSupport (s.domRestrict ψ) →
      (∃ C, LipschitzOnWith C ψ s) →
      ∃ (η : ℕ → E → ℝ) (G : E → ℝ),
        (∀ n, HasCompactSupport (s.domRestrict (η n)) ∧ ContDiffOn ℝ 1 (η n) s) ∧
        (∀ᵐ x ∂μ.restrict s,
          Tendsto (fun n => gapTestJet R (η n) x) atTop (𝓝 (gapTestJet R ψ x))) ∧
        IntegrableOn G s μ ∧ ∀ n, ∀ᵐ x ∂μ.restrict s,
          |gapEulerIntegrand R L (gapTestJet R h) (η n) x -
            gapEulerIntegrand R L 0 (η n) x| ≤ G x)
    (ψ : E → ℝ) (hc : HasCompactSupport (s.domRestrict ψ))
    (hlip : ∃ C, LipschitzOnWith C ψ s) :
    let w := gapTestJet R h
    let W := gapWeakIntegrand R (fun x => gapP (L x) (w x)) (fun x => gapB (L x) (w x))
      (fun x => gapC (L x) (w x)) h ψ
    IntegrableOn W s μ ∧ (∫ x in s, W x ∂μ) = 0 := by
  obtain ⟨η, G, hη, hjet, hG, hb⟩ := happrox ψ hc hlip
  exact gapWeakIntegrand_of_euler_difference hL (sub_euler_integrals_of_tendsto
    (fun n => h₁ (η n) (hη n).1 (hη n).2) (fun n => h₀ (η n) (hη n).1 (hη n).2)
    hjet hG hb)

end RemovableSingularityLean.LocalGeometry
