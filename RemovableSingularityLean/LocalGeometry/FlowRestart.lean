/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.LocalGeometry.FlowComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Restart and invariance under the differential

§2. Uniqueness on the overlap identifies the restarted solution.
Differentiating a restart with fixed target time shows that the spatial
differential transports the velocity field.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter
open scoped Topology ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : F → F} {Ψ : ℝ → F → F} {W D : Set F} {R : ℝ}
local notation "I" => Icc (-R) R
local notation "O" => Ioo (-R) R

/-- Restart a solution at any time on its interval and take a short step
in either direction. The original solution may start or end at the step. -/
theorem flow_restart_of_unique
    (hR : 0 < R) (h0 : ∀ x ∈ W, Ψ 0 x = x)
    (hz : ∀ x ∈ W, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) I)
    (hm : ∀ x ∈ W, MapsTo (fun s => Ψ s x) I D)
    (hu : ∀ {A : Set ℝ}, Convex ℝ A → ∀ {z w : ℝ → F},
      IsIntegralCurveOn z (fun _ => V) A → IsIntegralCurveOn w (fun _ => V) A →
      MapsTo z A D → MapsTo w A D → ∀ {a : ℝ}, a ∈ A → z a = w a → EqOn z w A)
    {J : Set ℝ} (hJ : Convex ℝ J) {z : ℝ → F}
    (hc : IsIntegralCurveOn z (fun _ => V) J) (hd : MapsTo z J D)
    {r t : ℝ} (hr : r ∈ J) (ht : t ∈ J) (hw : z r ∈ W) (hs : t - r ∈ I) :
    Ψ (t - r) (z r) = z t := by
  let A := uIcc 0 (t - r)
  have hA : A ⊆ I := uIcc_subset_Icc ⟨neg_nonpos.mpr hR.le, hR.le⟩ hs
  have hadd : MapsTo (fun s => s + r) A J := by
    intro s h
    apply hJ.ordConnected.uIcc_subset hr ht
    rcases mem_uIcc.mp h with h | h
    · exact mem_uIcc.mpr (.inl ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact mem_uIcc.mpr (.inr ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hshift : IsIntegralCurveOn (fun s => z (s + r)) (fun _ => V) A := by
    intro s h
    exact ((hc (s + r) (hadd h)).scomp s
      ((hasDerivAt_id' s).add_const r).hasDerivWithinAt hadd).congr_deriv (one_smul _ _)
  have he := hu (convex_uIcc _ _) ((hz _ hw).mono hA) hshift ((hm _ hw).mono_left hA)
    (hd.comp hadd) left_mem_uIcc (by simpa only [zero_add] using h0 _ hw)
  simpa only [sub_add_cancel] using he right_mem_uIcc

/-- Transport of the autonomous field under a C¹ solution map. -/
theorem fderiv_flow_velocity
    (hR : 0 < R) (h0 : ∀ x ∈ W, Ψ 0 x = x)
    (hz : ∀ x ∈ W, IsIntegralCurveOn (fun s => Ψ s x) (fun _ => V) I)
    (hm : ∀ x ∈ W, MapsTo (fun s => Ψ s x) I D)
    (hu : ∀ {A : Set ℝ}, Convex ℝ A → ∀ {z w : ℝ → F},
      IsIntegralCurveOn z (fun _ => V) A → IsIntegralCurveOn w (fun _ => V) A →
      MapsTo z A D → MapsTo w A D → ∀ {a : ℝ}, a ∈ A → z a = w a → EqOn z w A)
    (hW : IsOpen W) (hc : ContDiffOn ℝ 1 (Function.uncurry Ψ) (O ×ˢ W))
    {x : F} (hx : x ∈ W) {t : ℝ} (ht : t ∈ O) :
    fderiv ℝ (Ψ t) x (V x) = V (Ψ t x) := by
  have hzero : (0 : ℝ) ∈ O := ⟨neg_lt_zero.mpr hR, hR⟩
  have hx' : ∀ᶠ r in 𝓝 (0 : ℝ), Ψ r x ∈ W :=
    ((hz _ hx).continuousOn.continuousAt (Icc_mem_nhds hzero.1 hzero.2)).eventually
      (hW.eventually_mem (by simpa only [h0 x hx] using hx))
  have ht' : ∀ᶠ r in 𝓝 (0 : ℝ), t - r ∈ I :=
    (continuousAt_const.sub continuousAt_id).eventually
      (show I ∈ 𝓝 (t - (0 : ℝ)) by simpa only [sub_zero] using Icc_mem_nhds ht.1 ht.2)
  have hlaw : ∀ᶠ r in 𝓝 (0 : ℝ), Ψ (t - r) (Ψ r x) = Ψ t x := by
    filter_upwards [Icc_mem_nhds hzero.1 hzero.2, hx', ht'] with r hr hwr htr
    exact flow_restart_of_unique hR h0 hz hm hu (convex_Icc _ _) (hz x hx) (hm x hx)
      hr (Ioo_subset_Icc_self ht) hwr htr
  have hd : DifferentiableAt ℝ (Function.uncurry Ψ) (t, x) :=
    hc.differentiableOn_one.differentiableAt ((isOpen_Ioo.prod hW).mem_nhds ⟨ht, hx⟩)
  have hv : HasDerivAt (fun s => Ψ s x) (V x) 0 := by
    simpa only [h0 x hx] using (hz x hx 0 (Ioo_subset_Icc_self hzero)).hasDerivAt
      (Icc_mem_nhds hzero.1 hzero.2)
  let A := fderiv ℝ (Function.uncurry Ψ) (t, x)
  have he : A (-1, V x) = 0 := flow_derivative_cancel (h0 x hx) hv hlaw hd
  have h₁ : A (1, 0) = V (Ψ t x) := by
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl
    exact h.unique ((hz x hx t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have h₂ : fderiv ℝ (Ψ t) x = A.comp (ContinuousLinearMap.inr ℝ ℝ F) :=
    (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  rw [h₂]
  change A (0, V x) = _
  rw [← h₁, ← sub_eq_zero, ← map_sub]
  simpa only [Prod.mk_sub_mk, zero_sub, sub_zero] using he

end RemovableSingularityLean.LocalGeometry
