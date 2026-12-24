/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Localization
import RemovableSingularityLean.RemovalCriteria.WhiteEnergyPatch
import RemovableSingularityLean.RemovalCriteria.WhiteFlowCut
import RemovableSingularityLean.RemovalCriteria.WhiteFlowPatch
import Mathlib.Tactic.Linarith

/-!
# Energy of a patched variation

§1 and §3. Three flows give an exact energy identity at every
small time. The removed closed neighborhood may be arbitrarily small
inside the overlap. This permits the same argument for the first
variation and for logarithmic approximations of the second variation.
-/

public section

namespace RemovableSingularityLean.RemovalCriteria

open Filter Topology Set Bundle
open scoped Bundle ContDiff Manifold

local notation "I₃" => 𝓘(ℝ, E3)

variable {N : Type*} [EMetricSpace N] [ChartedSpace E3 N] [IsManifold I₃ ∞ N]
  [RiemannianBundle (fun x : N => TangentSpace I₃ x)]
  [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)]
  [MeasurableSpace N] [BorelSpace N]
  {G : (x : N) → TangentSpace I₃ x → ℝ} {S Ω V W : Set N} {p : N}

@[expose] def whiteFlowEnergy (G : (x : N) → TangentSpace I₃ x → ℝ)
    (S W : Set N) (X : (x : N) → TangentSpace I₃ x) (a : ℝ → ℝ) : Prop :=
  ∃ (δ : ℝ) (Φ : ℝ → N → N), 0 < δ ∧ Φ 0 = id ∧
    (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-δ) δ)) ∧
    (∀ t ∈ Ioo (-δ) δ, has_energy G (Φ t '' S) W (a t))

omit [IsContMDiffRiemannianBundle I₃ 4 E3 (fun x : N => TangentSpace I₃ x)] in
private theorem cut_flow {X : (x : N) → TangentSpace I₃ x} {ψ : N → ℝ} {a : ℝ → ℝ}
    (h : whiteFlowEnergy G S W X a) (hψ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ)
    (hx : ContMDiff I₃ (I₃).tangent 1 (fun z => TotalSpace.mk' E3 z (X z)))
    (hc : IsCompact (closure W)) (hs : closure {x | X x ≠ 0} ⊆ W) :
    ∃ (ε : ℝ) (Φ : ℝ → N → N), 0 < ε ∧ Φ 0 = id ∧
      (∀ x, IsMIntegralCurveOn (fun t => Φ t x) X (Ioo (-ε) ε)) ∧
      (∀ t ∈ Ioo (-ε) ε, has_energy G (Φ t '' S) W (a t)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ x, |ψ (Φ t x) - ψ x| < 1 / 8 := by
  obtain ⟨r, Φ, hr, h0, hf, he⟩ := h
  obtain ⟨δ, hδ, hle, hcut⟩ := white_flow_cut hψ hx
    (hc.of_isClosed_subset isClosed_closure (hs.trans subset_closure)) hr h0 hf
  have hsub := Ioo_subset_Ioo (neg_le_neg hle) hle
  exact ⟨δ, Φ, hδ, h0, fun x => (hf x).mono hsub, fun t ht => he t (hsub ht), hcut⟩

theorem white_flow_energy_patch {X Y P Q : (x : N) → TangentSpace I₃ x}
    {ψ : N → ℝ} {U K : Set N} {a b c : ℝ → ℝ}
    (hG : elliptic_integrand G) (hwc : IsCompact (closure W))
    (huc : IsCompact (closure U)) (huW : U ⊆ W)
    (hψ : ContMDiff I₃ 𝓘(ℝ, ℝ) 1 ψ) (hψU : {x | 0 < ψ x} ⊆ U)
    (hP : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (P x)))
    (hQ : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Q x)))
    (hY : ContMDiff I₃ (I₃).tangent 1 (fun x => TotalSpace.mk' E3 x (Y x)))
    (hPU : closure {x | P x ≠ 0} ⊆ U) (hQU : closure {x | Q x ≠ 0} ⊆ U)
    (hYW : closure {x | Y x ≠ 0} ⊆ W \ K)
    (hK : IsClosed K) (hpK : p ∈ K) (hKH : K ⊆ {x | 1 / 2 ≤ ψ x})
    (hkQ : Disjoint K (closure {x | Q x ≠ 0}))
    (hnear : ∀ x, 1 / 8 ≤ ψ x → P x = X x ∧ Q x = Y x)
    (hfar : ∀ x, ψ x ≤ 7 / 8 → Y x = X x ∧ Q x = P x)
    (ha : whiteFlowEnergy G S (W \ K) Y a)
    (hb : whiteFlowEnergy G (insert p S) U P b)
    (hc : whiteFlowEnergy G (insert p S) U Q c) :
    ∃ d : ℝ, whiteFlowEnergy G (insert p S) W X (fun r => a r + b r - c r + d) := by
  let H := {x | 1 / 2 ≤ ψ x}
  have hH : IsClosed H := isClosed_le continuous_const hψ.continuous
  have hHU : H ⊆ U := fun _ hz => hψU (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz)
  obtain ⟨s,A,hs,hA,hfA,heA,hcA⟩ := cut_flow ha hψ hY
    (hwc.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) hYW
  obtain ⟨t,B,ht,hB,hfB,heB,hcB⟩ := cut_flow hb hψ hP huc hPU
  obtain ⟨u,C,hu',hC,hfC,heC,hcC⟩ := cut_flow hc hψ hQ huc hQU
  have hinit := heB 0 ⟨neg_neg_of_pos ht, ht⟩
  rw [hB, image_id] at hinit
  obtain ⟨d, _, hd, _, _⟩ := hinit.split hK.measurableSet
  rw [inter_eq_self_of_subset_right (hKH.trans hHU)] at hd
  let δ := min s (min t u)
  have hδ : 0 < δ := lt_min hs (lt_min ht hu')
  have hδs : δ ≤ s := min_le_left _ _
  have hδt : δ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hδu : δ ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  have isub := Ioo_subset_Ioo (neg_le_neg hδs) hδs
  have it := Ioo_subset_Ioo (neg_le_neg hδt) hδt
  have iu := Ioo_subset_Ioo (neg_le_neg hδu) hδu
  obtain ⟨F, hF, hfF, hcF⟩ := white_flow_patch hB hA
    (fun z => (hfB z).mono it) (fun z => (hfA z).mono isub)
    (fun r hr => hcB r (it hr)) (fun r hr => hcA r (isub hr))
    (fun z hz => (hnear z hz).1) (fun z hz => (hfar z hz).1)
  refine ⟨d, δ, F, hδ, hF, hfF, ?_⟩
  · intro r hr
    have hYp : Y p = 0 := by
      by_contra hn
      exact (hYW (subset_closure hn)).2 hpK
    have hAp := variation_flow_fixed hY hA hfA hYp (isub hr)
    have hE : has_energy G (A r '' insert p S) (W \ K) (a r) := by
      rw [image_insert_eq, hAp]
      exact (heA r (isub hr)).insert_of_notMem fun h => h.2 hpK
    refine white_energy_patch hG hK.measurableSet hH.measurableSet hKH hHU (hHU.trans huW)
      hE (heB r (it hr)) (heC r (iu hr)) hd ?_ ?_ ?_ ?_ ?_
    · intro x hxH
      refine white_flow_germ _ hψ.continuous hδ hP hF hB hfF (fun z => (hfB z).mono it)
        hcF (fun r hr => hcB r (it hr)) ?_ hr
      intro y hy
      exact (hnear y (by linarith [(abs_lt.mp hy).1, show 1 / 2 ≤ ψ x from hxH])).1.symm
    · intro x hxH
      refine white_flow_germ _ hψ.continuous hδ hY hF hA hfF (fun z => (hfA z).mono isub)
        hcF (fun r hr => hcA r (isub hr)) ?_ hr
      intro y hy
      have hu : ψ x < 1 / 2 := lt_of_not_ge hxH.2
      exact (hfar y (by linarith [(abs_lt.mp hy).2])).1.symm
    · intro x hxH
      refine white_flow_germ _ hψ.continuous hδ hQ hB hC (fun z => (hfB z).mono it)
        (fun z => (hfC z).mono iu) (fun r hr => hcB r (it hr)) (fun r hr => hcC r (iu hr)) ?_ hr
      intro y hy
      have hu : ψ x < 1 / 2 := lt_of_not_ge hxH.2
      exact (hfar y (by linarith [(abs_lt.mp hy).2])).2.symm
    · intro x hxH
      refine white_flow_germ _ hψ.continuous hδ hY hC hA (fun z => (hfC z).mono iu)
        (fun z => (hfA z).mono isub) (fun r hr => hcC r (iu hr)) (fun r hr => hcA r (isub hr)) ?_ hr
      intro y hy
      exact (hnear y (by linarith [(abs_lt.mp hy).1, show 1 / 2 ≤ ψ x from hxH.1])).2
    · intro x hxK
      refine variation_flow_germ hQ hC hfC (iu hr) ?_
      exact fun he => Set.disjoint_left.mp hkQ hxK he

end RemovableSingularityLean.RemovalCriteria
