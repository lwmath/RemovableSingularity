/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteBoundary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Regularity of a transverse boundary trace

§3. Invert the parameter and the local defining equation as
joint coordinates. Continuity identifies the selected height with
the second coordinate of the inverse on the zero slice.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology FiniteGenus

private theorem trace_zero_slice {F : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (t, b t)) (hd : fderiv ℝ F (t, b t) (0, 1) ≠ 0)
    (hb : ContinuousAt b t) (he : ∀ᶠ s in 𝓝 t, F (s, b s) = 0) :
    ContDiffAt ℝ 2 b t := by
  let H : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, F q)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F (t, b t))
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hH : ContDiffAt ℝ 2 H (t, b t) := contDiffAt_fst.prodMk hF
  have hL : HasFDerivAt H L (t, b t) :=
    hasFDerivAt_fst.prodMk (hF.differentiableAt h2).hasFDerivAt
  have hi : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    have hx : x = 0 := congrArg Prod.fst h
    subst x
    have hy : fderiv ℝ F (t, b t) (0, y) = 0 := congrArg Prod.snd h
    rw [show ((0, y) : ℝ × ℝ) = y • ((0, 1) : ℝ × ℝ) by
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one], map_smul, smul_eq_mul] at hy
    exact Prod.ext rfl ((mul_eq_zero.mp hy).resolve_right hd)
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hA : HasFDerivAt H (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t, b t) := hL
  let G := hH.localInverse hA h2
  have hG : ContDiffAt ℝ 2 G (H (t, b t)) := hH.to_localInverse hA h2
  have hleft : ∀ᶠ q in 𝓝 (t, b t), G (H q) = q :=
    (hH.hasStrictFDerivAt hA h2).eventually_left_inverse
  rw [show H (t, b t) = (t, 0) from Prod.ext rfl he.self_of_nhds] at hG
  have hg := hG.comp t (f := fun s : ℝ => (s, (0 : ℝ))) (contDiffAt_id.prodMk contDiffAt_const)
  refine hg.snd.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun s => (s, b s)) (𝓝 t) (𝓝 (t, b t)) := continuousAt_id.prodMk hb
  filter_upwards [ht.eventually hleft, he] with s hs hzero
  change G (s, F (s, b s)) = (s, b s) at hs
  rw [hzero] at hs
  exact congrArg Prod.snd hs.symm

/-- A continuous height over a C² curve is C² if the trace lies on the
surface and the height direction has small tangential projection. -/
theorem white_trace_contDiff {S : Set E3} (hs : embedded_surface S)
    {n : E3} (hn : ‖n‖ = 1) {a : ℝ → E3} {b : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hb : Continuous b)
    (hz : ∀ t, a t + b t • n ∈ S)
    (ht : ∀ t, ‖surfaceProjection hs (a t + b t • n) n‖ ≤ 1 / 2) :
    ContDiff ℝ 2 b := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  let z := a t + b t • n
  obtain ⟨f, hf⟩ := hs z (hz t)
  have hc : ContDiffAt ℝ 2 f z := hf.1.contDiffAt
  have hn' : fderiv ℝ f z n ≠ 0 := by
    intro he
    have hv : surfaceProjection hs z n = n := by
      rw [surfaceProjection_of_equation hs (hz t) hf]
      exact Submodule.starProjection_eq_self_iff.mpr he
    have h : ‖surfaceProjection hs z n‖ ≤ 1 / 2 := ht t
    rw [hv, hn] at h
    norm_num at h
  let G : ℝ × ℝ → E3 := fun q => a q.1 + q.2 • n
  have hG : ContDiff ℝ 2 G :=
    (ha.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hF : ContDiffAt ℝ 2 (f ∘ G) (t, b t) := hc.comp _ (f := G) hG.contDiffAt
  apply trace_zero_slice hF _ hb.continuousAt
  · have hcont : Continuous (fun s => a s + b s • n) :=
      ha.continuous.add (hb.smul continuous_const)
    filter_upwards [(hcont.tendsto t).eventually hf.2.2] with s h
    exact h.mp (hz s)
  · have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    have hline : HasDerivAt (fun s : ℝ => a t + s • n) n (b t) := by
      simpa only [one_smul] using ((hasDerivAt_id' (b t)).smul_const n).const_add (a t)
    have h₁ := (hc.differentiableAt h2).hasFDerivAt.comp_hasDerivAt (b t) hline
    have h₂ := (hF.differentiableAt h2).hasFDerivAt.comp_hasDerivAt (b t)
      ((hasDerivAt_const (b t) t).prodMk (hasDerivAt_id (b t)))
    exact (h₂.unique h₁).trans_ne hn'

end RemovableSingularityLean.RemovalCriteria
