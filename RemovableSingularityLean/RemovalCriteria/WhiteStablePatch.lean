/- Copyright (c) 2026 RemovableSingularityLean contributors. All rights reserved. -/
module

public import RemovableSingularityLean.Foundations.Localization
public import RemovableSingularityLean.RemovalCriteria.WhiteSecondTest
import RemovableSingularityLean.RemovalCriteria.WhiteFlowEnergy
import RemovableSingularityLean.RemovalCriteria.WhiteStableFields
import RemovableSingularityLean.RemovalCriteria.WhiteStableWindow
import Mathlib.Tactic.Linarith

/-!
# Stability on the full test domain

§1 and §3. Keep the exterior field and compare the two local
accelerations on the same window. Their difference costs at most an
arbitrary positive error. The energy of the fixed inner set contributes
only a constant.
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

theorem white_stable_patch (hG : elliptic_integrand G)
    (ho : IsOpen Ω) (hΩ : p ∈ Ω) (hv : V ∈ 𝓝 p)
    (h : stable G S (Ω \ {p})) (hlocal : whiteApproximation G (insert p S) V p) :
    stable G (insert p S) Ω := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  obtain ⟨U, hu, hpu, hsub, huc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := p)) (ho.inter isOpen_interior)
    (singleton_subset_iff.mpr ⟨hΩ, mem_interior_iff_mem_nhds.mpr hv⟩)
  have hpU : p ∈ U := hpu (mem_singleton _)
  have hUV : closure U ⊆ V := hsub.trans (inter_subset_right.trans interior_subset)
  apply white_stable_window hG hu huc (hsub.trans inter_subset_left)
  intro X hx W hw hwc hwΩ hxW huW ε hε
  obtain ⟨ψ,P,hψ,hψp,hψU,hP,hPU,hget⟩ := white_stable_fields hx hu hpU hxW huW
  have hD : {x | 7 / 8 < ψ x} ∈ 𝓝 p :=
    hψ.continuous.continuousAt.eventually (lt_mem_nhds (by rw [hψp]; norm_num : 7 / 8 < ψ p))
  obtain ⟨Q,b,c,hQ,hQU,hzero,heq,hb,hc,hbc⟩ :=
    hlocal P hP U hu huc hUV hPU _ hD ε hε
  obtain ⟨Y,K,hY,hK,hKp,hKH,hYW,hKQ,hnear,hfar⟩ :=
    hget Q hQ hQU hzero (fun x hx => heq x (not_lt.mpr hx))
  have hsmall : closure (W \ K) ⊆ Ω \ {p} := by
    intro x hxc
    refine ⟨hwΩ (closure_mono sdiff_subset hxc), ?_⟩
    rintro rfl
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hxc K hKp
    exact hy'.2 hy
  obtain ⟨s,A,a,hs,hA,hfA,heA,da,α,hα,hda,hda'⟩ := h Y hY (W \ K) (hw.sdiff hK)
    (hwc.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) hsmall hYW
  obtain ⟨t,B,f,db,ht,hB,hfB,heB,hdb,hdb'⟩ := hb
  obtain ⟨u,C,g,dc,hu',hC,hfC,heC,hdc,hdc'⟩ := hc
  obtain ⟨d,δ,F,hδ,hF,hfF,heF⟩ :=
    white_flow_energy_patch (X := X) (p := p) (S := S) (a := a) (b := f) (c := g)
      hG hwc huc huW hψ hψU hP hQ hY hPU hQU hYW hK (mem_of_mem_nhds hKp) hKH hKQ hnear hfar
      ⟨s,A,hs,hA,hfA,heA⟩ ⟨t,B,ht,hB,hfB,heB⟩ ⟨u,C,hu',hC,hfC,heC⟩
  refine ⟨δ,F,fun r => a r + f r - g r + d,hδ,hF,hfF,heF,
    fun r => da r + db r - dc r,α + b - c,by linarith,?_,(hda'.add hdb').sub hdc'⟩
  filter_upwards [hda,hdb,hdc] with r ha hb hc
  exact ((ha.add hb).sub hc).add_const d

end RemovableSingularityLean.RemovalCriteria
