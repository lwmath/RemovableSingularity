/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Localization
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel

/-!
# Localized energy for the extended surface

§3. Use the inner variation in a measurable neighborhood
of the puncture. The two exterior variations agree beyond that
neighborhood, so their common energy cancels.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Set Filter Bundle MeasureTheory
open scoped Bundle ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N]
    [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
    [MeasurableSpace N] [BorelSpace N]
    {G : (x : N) → TangentSpace I₃ x → ℝ}

/-- Join the densities on the two parts of a window cut by a measurable set. -/
theorem white_energy_join {X W H : Set N} {a b : ℝ} (hH : MeasurableSet H)
    (hHW : H ⊆ W) (ha : has_energy G X H a) (hb : has_energy G X (W \ H) b) :
    has_energy G X W (a + b) := by
  classical
  obtain ⟨hm, f, hf, hdf, rfl⟩ := ha
  obtain ⟨hn, g, hg, hdg, rfl⟩ := hb
  let d := H.piecewise f g
  have he : EqOn f d (X ∩ H) := fun _ hx => (piecewise_eq_of_mem H f g hx.2).symm
  have he' : EqOn g d (X ∩ (W \ H)) :=
    fun _ hx => (piecewise_eq_of_notMem H f g hx.2.2).symm
  have hu : X ∩ H ∪ X ∩ (W \ H) = X ∩ W := by
    rw [← inter_union_distrib_left, union_sdiff_cancel hHW]
  have hmeas := hm.union hn
  have hi := (hf.congr_fun he hm).union (hg.congr_fun he' hn)
  rw [hu] at hmeas hi
  refine ⟨hmeas, d, hi, ?_, ?_⟩
  · intro x hx
    rw [← hu] at hx
    rcases hx with hx | hx
    · rw [← he hx]
      exact hdf x hx
    · rw [← he' hx]
      exact hdg x hx
  · rw [← integral_inter_add_sdiff hH hi, inter_assoc, inter_eq_self_of_subset_right hHW,
      inter_sdiff_assoc]
    exact congrArg₂ (· + ·) (setIntegral_congr_fun hm he) (setIntegral_congr_fun hn he')

variable [IsManifold I₃ ∞ N]
    [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]

/-- The change from the reference surface on the inner window adds to
the exterior energy after restoring the energy on the removed set. -/
theorem white_energy_patch {X Y P Q S W U H K : Set N} {a b c d : ℝ}
    (hG : elliptic_integrand G) (hK : MeasurableSet K) (hH : MeasurableSet H)
    (hKH : K ⊆ H) (hHU : H ⊆ U) (hHW : H ⊆ W)
    (ha : has_energy G Y (W \ K) a) (hb : has_energy G P U b)
    (hc : has_energy G Q U c) (hd : has_energy G S K d)
    (hXP : ∀ x ∈ H, X =ᶠ[𝓝 x] P) (hXY : ∀ x ∈ W \ H, X =ᶠ[𝓝 x] Y)
    (hPQ : ∀ x ∈ U \ H, P =ᶠ[𝓝 x] Q) (hQY : ∀ x ∈ H \ K, Q =ᶠ[𝓝 x] Y)
    (hQS : ∀ x ∈ K, Q =ᶠ[𝓝 x] S) :
    has_energy G X W (a + b - c + d) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := ha.split hH
  rw [sdiff_inter_right_comm, inter_eq_self_of_subset_right hHW] at ha₁
  rw [sdiff_sdiff, union_eq_self_of_subset_left hKH] at ha₂
  obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hb.split hH
  obtain ⟨c₁, c₂, hc₁, hc₂, rfl⟩ := hc.split hH
  rw [inter_eq_self_of_subset_right hHU] at hb₁ hc₁
  obtain ⟨k, j, hk, hj, rfl⟩ := hc₁.split hK
  rw [inter_eq_self_of_subset_right hKH] at hk
  rw [(hk.congr_surface hQS).unique hd hG, (hj.congr_surface hQY).unique ha₁ hG,
    (hb₂.congr_surface hPQ).unique hc₂ hG,
    show a₁ + a₂ + (b₁ + c₂) - (d + a₁ + c₂) + d = b₁ + a₂ by abel]
  exact white_energy_join hH hHW (hb₁.congr_surface fun x hx => (hXP x hx).symm)
    (ha₂.congr_surface fun x hx => (hXY x hx).symm)

end RemovableSingularityLean.RemovalCriteria
