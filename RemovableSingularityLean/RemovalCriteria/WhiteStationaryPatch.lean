/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Localization
import RemovableSingularityLean.RemovalCriteria.WhiteFlowEnergy
import RemovableSingularityLean.RemovalCriteria.WhitePatchFields
import RemovableSingularityLean.RemovalCriteria.WhiteStationaryWindow
import Mathlib.Tactic.Linarith

/-!
# Stationarity of the extension on the full ambient open set

§3. For one compactly supported test, subtract the energy of the
overlap field from the sum of the energies in the chart and away from the
puncture. Germ equality along a band gives an identity for finite times,
so differentiation requires no decomposition formula for the first variation.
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

theorem white_stationary_patch (hG : elliptic_integrand G)
    (ho : IsOpen Ω) (hΩ : p ∈ Ω) (hv : V ∈ 𝓝 p)
    (h : stationary G S (Ω \ {p})) (hlocal : stationary G (insert p S) V) :
    stationary G (insert p S) Ω := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  obtain ⟨U, hu, hpu, hsub, huc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) (ho.inter isOpen_interior)
    (singleton_subset_iff.mpr ⟨hΩ, mem_interior_iff_mem_nhds.mpr hv⟩)
  have hpU : p ∈ U := hpu (mem_singleton _)
  have hUV : closure U ⊆ V := hsub.trans (inter_subset_right.trans interior_subset)
  apply white_stationary_window hG hu huc (hsub.trans inter_subset_left)
  intro X hx W hw hwc hwΩ hxW huW
  obtain ⟨ψ, P, Q, Y, hψ, hψp, hψU, hP, hQ, hY, hPU, hQU, hYW, hnear, hfar, hzero⟩ :=
    white_patch_fields hx hu hpU hxW
  let H := {x | 1 / 2 ≤ ψ x}
  let K := {x | 31 / 32 ≤ ψ x}
  have hK : IsClosed K := isClosed_le continuous_const hψ.continuous
  have hKH : K ⊆ H := fun _ hz => le_trans (by norm_num : (1 / 2 : ℝ) ≤ 31 / 32) hz
  have hsmall : closure (W \ K) ⊆ Ω \ {p} := by
    intro x hx
    refine ⟨hwΩ (closure_mono sdiff_subset hx), ?_⟩
    have hcl : closure (W \ K) ⊆ {x | ψ x ≤ 31 / 32} :=
      closure_minimal (fun y hy => show ψ y ≤ 31 / 32 from
        le_of_not_ge (show ¬ 31 / 32 ≤ ψ y from hy.2)) (isClosed_le hψ.continuous continuous_const)
    intro hxp
    have hh : ψ x ≤ 31 / 32 := hcl hx
    rw [show x = p from hxp, hψp] at hh
    norm_num at hh
  have hpK : p ∈ K := by
    change 31 / 32 ≤ ψ p
    rw [hψp]
    norm_num
  have hKQ : Disjoint K (closure {x | Q x ≠ 0}) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxK he
    have hcl : closure {y | Q y ≠ 0} ⊆ {y | ψ y ≤ 15 / 16} :=
      closure_minimal (fun y hy => le_of_not_ge (fun h => hy (hzero y h).1))
        (isClosed_le hψ.continuous continuous_const)
    linarith [show ψ x ≤ 15 / 16 from hcl he, show 31 / 32 ≤ ψ x from hxK]
  obtain ⟨s,A,a,hs,hA,hfA,heA,ha⟩ :=
    h Y hY (W \ K) (hw.sdiff hK) (hwc.of_isClosed_subset isClosed_closure
      (closure_mono sdiff_subset)) hsmall hYW
  obtain ⟨t,B,b,ht,hB,hfB,heB,hb⟩ := hlocal P hP U hu huc hUV hPU
  obtain ⟨u,C,c,hu',hC,hfC,heC,hc⟩ := hlocal Q hQ U hu huc hUV hQU
  obtain ⟨d,δ,F,hδ,hF,hfF,heF⟩ :=
    white_flow_energy_patch (X := X) (p := p) (S := S) (a := a) (b := b) (c := c)
      hG hwc huc huW hψ hψU hP hQ hY hPU hQU hYW hK hpK hKH hKQ hnear hfar
      ⟨s,A,hs,hA,hfA,heA⟩ ⟨t,B,ht,hB,hfB,heB⟩ ⟨u,C,hu',hC,hfC,heC⟩
  refine ⟨δ,F,fun r => a r + b r - c r + d,hδ,hF,hfF,heF,?_⟩
  simpa only [add_zero, sub_zero] using! ((ha.add hb).sub hc).add_const d

end RemovableSingularityLean.RemovalCriteria
