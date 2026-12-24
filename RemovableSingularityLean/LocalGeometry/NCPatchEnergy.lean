/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.RemovalCriteria.WhiteFlowEnergy
import RemovableSingularityLean.RemovalCriteria.WhiteFlowCut
import RemovableSingularityLean.RemovalCriteria.WhiteFlowPatch
import Mathlib.Tactic.Linarith

/-!
# Localizing a difference of measured energies

§2. Suppose two fields differ only in a region where
they agree with a second pair defined in a smaller window. A cutoff
separates that region from the places where the fields were changed.
The two energy differences agree for small times, before taking any
derivative.
-/

public section

namespace RemovableSingularityLean.LocalGeometry

open Set Filter Topology Bundle RemovalCriteria
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  {X Y P Q : (x : N) → TangentSpace I₃ x} {ψ : N → ℝ} {S W U : Set N}

private theorem nc_compare_germ {Φ Ψ : ℝ → N → N} {r s : ℝ}
    (hψ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)))
    (hK : IsCompact (closure {x | X x ≠ 0})) (hL : IsCompact (closure {x | Y x ≠ 0}))
    (hr : 0 < r) (hs : 0 < s) (hΦ : Φ 0 = id) (hΨ : Ψ 0 = id)
    (hf : ∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-r) r))
    (hg : ∀ x, IsMIntegralCurveOn (fun t => Ψ t x) Y (Ioo (-s) s)) :
    ∀ᶠ t in 𝓝 0, ∀ x : N, (∀ y, |ψ y - ψ x| < 3 / 8 → X y = Y y) →
      Φ t '' S =ᶠ[𝓝 x] Ψ t '' S := by
  obtain ⟨i,hi,hir,hi'⟩ := white_flow_cut hψ hX hK hr hΦ hf
  obtain ⟨j,hj,hjs,hj'⟩ := white_flow_cut hψ hY hL hs hΨ hg
  have h := lt_min hi hj
  have hu := Ioo_subset_Ioo (neg_le_neg (min_le_left i j)) (min_le_left i j)
  have hv := Ioo_subset_Ioo (neg_le_neg (min_le_right i j)) (min_le_right i j)
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos h) h] with t ht x he
  exact white_flow_germ S hψ.continuous h hY hΦ hΨ
    (fun z => (hf z).mono (hu.trans (Ioo_subset_Ioo (neg_le_neg hir) hir)))
    (fun z => (hg z).mono (hv.trans (Ioo_subset_Ioo (neg_le_neg hjs) hjs)))
    (fun a ha => hi' a (hu ha)) (fun a ha => hj' a (hv ha)) he ht

variable [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ}

private theorem nc_cancel_energy {A B C D H : Set N} {a b c d : ℝ}
    (hG : elliptic_integrand G) (hH : MeasurableSet H) (hU : H ⊆ U) (hW : H ⊆ W)
    (ha : has_energy G A W a) (hb : has_energy G B W b)
    (hc : has_energy G C U c) (hd : has_energy G D U d)
    (hac : ∀ x ∈ H, A =ᶠ[𝓝 x] C) (hbd : ∀ x ∈ H, B =ᶠ[𝓝 x] D)
    (hab : ∀ x ∈ W \ H, A =ᶠ[𝓝 x] B) (hcd : ∀ x ∈ U \ H, C =ᶠ[𝓝 x] D) :
    a - b = c - d := by
  obtain ⟨_,_,ha₁,ha₂,rfl⟩ := ha.split hH
  obtain ⟨_,_,hb₁,hb₂,rfl⟩ := hb.split hH
  obtain ⟨_,_,hc₁,hc₂,rfl⟩ := hc.split hH
  obtain ⟨_,_,hd₁,hd₂,rfl⟩ := hd.split hH
  rw [inter_eq_self_of_subset_right hW] at ha₁ hb₁
  rw [inter_eq_self_of_subset_right hU] at hc₁ hd₁
  rw [(ha₁.congr_surface hac).unique hc₁ hG, (hb₁.congr_surface hbd).unique hd₁ hG,
    (ha₂.congr_surface hab).unique hb₂ hG, (hc₂.congr_surface hcd).unique hd₂ hG,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Localize the difference of two energy germs on the original surface
to the difference for the smaller-window fields. -/
theorem nc_patch_energy {a b c d : ℝ → ℝ}
    (hG : elliptic_integrand G) (hwc : IsCompact (closure W))
    (huc : IsCompact (closure U)) (huW : U ⊆ W)
    (hψ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ) (hψU : {x | 0 < ψ x} ⊆ U)
    (hX : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (X x)))
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)))
    (hP : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (P x)))
    (hQ : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Q x)))
    (hXW : closure {x | X x ≠ 0} ⊆ W) (hYW : closure {x | Y x ≠ 0} ⊆ W)
    (hPU : closure {x | P x ≠ 0} ⊆ U) (hQU : closure {x | Q x ≠ 0} ⊆ U)
    (hnear : ∀ x, 1 / 8 ≤ ψ x → P x = X x ∧ Q x = Y x)
    (hfar : ∀ x, ψ x ≤ 7 / 8 → Y x = X x ∧ Q x = P x)
    (ha : whiteFlowEnergy G S W X a) (hb : whiteFlowEnergy G S W Y b)
    (hc : whiteFlowEnergy G S U P c) (hd : whiteFlowEnergy G S U Q d) :
    (a - b) =ᶠ[𝓝 0] (c - d) := by
  let H := {x | 1 / 2 ≤ ψ x}
  have hH : IsClosed H := isClosed_le continuous_const hψ.continuous
  have hU : H ⊆ U := fun _ hx => hψU (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx)
  have kX := hwc.of_isClosed_subset isClosed_closure (hXW.trans subset_closure)
  have kY := hwc.of_isClosed_subset isClosed_closure (hYW.trans subset_closure)
  have kP := huc.of_isClosed_subset isClosed_closure (hPU.trans subset_closure)
  have kQ := huc.of_isClosed_subset isClosed_closure (hQU.trans subset_closure)
  obtain ⟨_,A,hr,hA,hfA,heA⟩ := ha
  obtain ⟨_,B,hs,hB,hfB,heB⟩ := hb
  obtain ⟨_,C,hu,hC,hfC,heC⟩ := hc
  obtain ⟨_,D,hv,hD,hfD,heD⟩ := hd
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hr) hr, Ioo_mem_nhds (neg_neg_of_pos hs) hs,
    Ioo_mem_nhds (neg_neg_of_pos hu) hu, Ioo_mem_nhds (neg_neg_of_pos hv) hv,
    nc_compare_germ (S := S) hψ hX hP kX kP hr hu hA hC hfA hfC,
    nc_compare_germ (S := S) hψ hY hQ kY kQ hs hv hB hD hfB hfD,
    nc_compare_germ (S := S) hψ hX hY kX kY hr hs hA hB hfA hfB,
    nc_compare_germ (S := S) hψ hP hQ kP kQ hu hv hC hD hfC hfD]
      with t ht ht' ht'' ht''' hac hbd hab hcd
  have hn (x : N) (hx : x ∈ H) (y) (hy : |ψ y - ψ x| < 3 / 8) :=
    hnear y (by linarith only [(abs_lt.mp hy).1, show 1 / 2 ≤ ψ x from hx])
  have hf (x : N) (hx : x ∉ H) (y) (hy : |ψ y - ψ x| < 3 / 8) :=
    hfar y (by linarith only [(abs_lt.mp hy).2, show ψ x < 1 / 2 from lt_of_not_ge hx])
  exact nc_cancel_energy hG hH.measurableSet hU (hU.trans huW)
    (heA _ ht) (heB _ ht') (heC _ ht'') (heD _ ht''')
    (fun x hx => hac x fun y hy => (hn x hx y hy).1.symm)
    (fun x hx => hbd x fun y hy => (hn x hx y hy).2.symm)
    (fun x hx => hab x fun y hy => (hf x hx.2 y hy).1.symm)
    (fun x hx => hcd x fun y hy => (hf x hx.2 y hy).2.symm)

end RemovableSingularityLean.LocalGeometry
