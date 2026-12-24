/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Weights.BandAtoms
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum

/-!
# Local continuation of a transverse atom

§6. Differentiation in the signed height multiplies the normal
derivative of the local equation by the distance to the puncture.
The implicit function describes all nearby intersections.
-/

public section

namespace RemovableSingularityLean.Weights

open Filter Topology

theorem band_implicit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {z : X} {p n : X → E3} {S : Set E3} {t : ℝ} {f : E3 → ℝ}
    (hp : ContDiffAt ℝ 1 p z) (hn : ContDiffAt ℝ 1 n z) (h0 : 0 < ‖p z‖)
    (ht : bandPoint (p z) (n z) t ∈ S)
    (hf : defines_surface_at 2 f S (bandPoint (p z) (n z) t))
    (hd : fderiv ℝ f (bandPoint (p z) (n z) t) (n z) ≠ 0) :
    ∃ a : X → ℝ, a z = t ∧ ContDiffAt ℝ 1 a z ∧
      (∀ᶠ w in 𝓝 z, bandPoint (p w) (n w) (a w) ∈ S) ∧
      (∀ᶠ q : X × ℝ in 𝓝 (z,t), bandPoint (p q.1) (n q.1) q.2 ∈ S → q.2 = a q.1) := by
  let P := fun q : X × ℝ => bandPoint (p q.1) (n q.1) q.2
  let R := f ∘ P
  have hP : ContDiffAt ℝ 1 P (z,t) := by
    have hu := hp.comp (f := Prod.fst) (z,t) contDiffAt_fst
    have hv := hn.comp (f := Prod.fst) (z,t) contDiffAt_fst
    exact hu.add ((contDiffAt_snd.mul (hu.norm ℝ (norm_pos_iff.mp h0))).smul hv)
  have hc : ContDiffAt ℝ 1 f (P (z,t)) :=
    (show ContDiffAt ℝ 2 f (P (z,t)) from hf.1.contDiffAt).of_le (by norm_num)
  have hR : ContDiffAt ℝ 1 R (z,t) := hc.comp (z,t) hP
  have hzero : R (z,t) = 0 := hf.2.2.self_of_nhds.mp ht
  have hv : HasDerivAt (fun u => P (z,u)) (‖p z‖ • n z) t := by
    simpa only [P,bandPoint,one_mul] using
      (((hasDerivAt_id' t).mul_const ‖p z‖).smul_const (n z)).const_add (p z)
  have hdr : HasDerivAt (fun u => R (z,u)) (fderiv ℝ f (P (z,t)) (‖p z‖ • n z)) t :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hv
  have hne : fderiv ℝ f (P (z,t)) (‖p z‖ • n z) ≠ 0 := by
    rw [map_smul,smul_eq_mul]
    exact mul_ne_zero h0.ne' hd
  have hi : (fderiv ℝ R (z,t) ∘L ContinuousLinearMap.inr ℝ X ℝ).IsInvertible := by
    have hu : HasFDerivAt (fun u : ℝ => (z,u)) (ContinuousLinearMap.inr ℝ X ℝ) t :=
      (hasFDerivAt_const z t (𝕜 := ℝ)).prodMk (hasFDerivAt_id _)
    exact ⟨_,(hdr.hasFDerivAt_equiv hne).unique
      ((hR.differentiableAt one_ne_zero).hasFDerivAt.comp t hu)⟩
  let a := hR.implicitFunction one_ne_zero hi
  have ha : a z = t := hR.implicitFunction_apply_self one_ne_zero hi
  have hs : ContDiffAt ℝ 1 a z := hR.contDiffAt_implicitFunction one_ne_zero hi
  have he : ∀ᶠ q in 𝓝 (z,t), P q ∈ S ↔ a q.1 = q.2 := by
    filter_upwards [hP.continuousAt.eventually hf.2.2,
      hR.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with q hq hq'
    rw [hzero] at hq'
    exact hq.trans hq'
  have hlim : Tendsto (fun w => (w,a w)) (𝓝 z) (𝓝 (z,t)) := by
    rw [← ha]
    exact continuousAt_id.prodMk hs.continuousAt
  exact ⟨a,ha,hs,(hlim.eventually he).mono fun _ h => h.mpr rfl,
    he.mono fun _ h hm => (h.mp hm).symm⟩

end RemovableSingularityLean.Weights
